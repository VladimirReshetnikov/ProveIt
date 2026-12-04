use acted_fusion_spine_deque::{
    ActedFusionSpineDeque, AffineSumMonoid, CdfrFingerprintMonoid,
};

struct SplitMix64(u64);

impl SplitMix64 {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn gen_range_usize(&mut self, lo: usize, hi_inclusive: usize) -> usize {
        let span = (hi_inclusive - lo + 1) as u64;
        lo + (self.next_u64() % span) as usize
    }

    fn gen_range_i128(&mut self, lo: i128, hi_inclusive: i128) -> i128 {
        let span = (hi_inclusive - lo + 1) as u64;
        lo + (self.next_u64() % span) as i128
    }
}

fn run_affine_acted_fuzz(steps: usize, seed: u64) {
    let mut rng = SplitMix64(seed);
    let mut pool: Vec<(ActedFusionSpineDeque<AffineSumMonoid>, Vec<i128>)> = (0..10)
        .map(|_| (ActedFusionSpineDeque::empty(AffineSumMonoid, 6), Vec::new()))
        .collect();
    let mut snapshots = Vec::new();

    for step in 0..steps {
        let op_w = rng.gen_range_usize(0, 99);
        let idx = rng.gen_range_usize(0, 9);
        let (mut t, mut r) = pool[idx].clone();

        if op_w < 22 {
            let v = rng.gen_range_i128(-20, 20);
            t = t.push_left(v);
            r.insert(0, v);
        } else if op_w < 44 {
            let v = rng.gen_range_i128(-20, 20);
            t = t.push_right(v);
            r.push(v);
        } else if op_w < 58 && !r.is_empty() {
            let (v, nt) = t.pop_left().expect("non-empty pop_left");
            assert_eq!(v, r[0], "step {step} pop_left mismatch");
            t = nt;
            r.remove(0);
        } else if op_w < 72 && !r.is_empty() {
            let (nt, v) = t.pop_right().expect("non-empty pop_right");
            assert_eq!(v, *r.last().unwrap(), "step {step} pop_right mismatch");
            t = nt;
            r.pop();
        } else if op_w < 82 {
            let idx2 = rng.gen_range_usize(0, 9);
            let (t2, r2) = &pool[idx2];
            if r.len() + r2.len() <= 400 {
                t = ActedFusionSpineDeque::concat(&t, t2);
                r.extend_from_slice(r2);
            }
        } else if op_w < 90 {
            t = t.reverse();
            r.reverse();
        } else if op_w < 96 {
            let a = rng.gen_range_i128(1, 3);
            let b = rng.gen_range_i128(-5, 5);
            t = t.apply_all((a, b));
            for x in &mut r {
                *x = a * *x + b;
            }
        } else {
            let idx2 = rng.gen_range_usize(0, 9);
            pool[idx2] = (t.clone(), r.clone());
        }

        pool[idx] = (t.clone(), r.clone());
        let expected_sum: i128 = r.iter().sum();
        assert_eq!(t.len(), r.len());
        assert_eq!(*t.measure_all(), expected_sum);
        assert_eq!(t.to_vec(), r);

        if !r.is_empty() {
            let n = r.len();
            for ci in [0, n / 2, n - 1] {
                assert_eq!(t.get(ci), Some(r[ci]));
            }
            for _ in 0..3 {
                let p = rng.gen_range_usize(0, n);
                let q = rng.gen_range_usize(0, n);
                let (lo, hi) = if p <= q { (p, q) } else { (q, p) };
                let sub_sum: i128 = r[lo..hi].iter().sum();
                assert_eq!(t.query_range(lo, hi), sub_sum);
            }
        }

        if step % 100 == 0 {
            snapshots.push((t, r));
        }
    }

    for (st, sr) in snapshots {
        assert_eq!(st.to_vec(), sr);
        assert_eq!(*st.measure_all(), sr.iter().sum::<i128>());
    }
    println!("[PASS] {steps}-step Affine-Action + Reverse + Range-Query persistent fuzz test passed!");
}

fn run_cdfr_fingerprint_ops(seed: u64) {
    let pal = [1u64, 2, 3, 4, 5, 4, 3, 2, 1];
    let mut seq = vec![9u64, 8, 7];
    seq.extend_from_slice(&pal);
    seq.extend_from_slice(&[6, 5, 4]);
    seq.extend_from_slice(&pal);
    seq.extend_from_slice(&[3, 2]);

    let t1 = ActedFusionSpineDeque::from_iter(CdfrFingerprintMonoid, 6, seq.iter().copied());
    let mut t2 = ActedFusionSpineDeque::empty(CdfrFingerprintMonoid, 6);
    for &x in seq.iter().rev() {
        t2 = t2.push_left(x);
    }

    assert!(t1.equals_by_summary(&t2));
    assert!(t1.is_palindrome(3, 12));
    assert!(t1.is_palindrome(15, 24));
    assert!(!t1.is_palindrome(0, 12));
    assert!(t1.substring_equals(3, 12, &t2, 15, 24));
    assert!(t1.reverse().equals_by_summary(&t2.reverse()));
    assert!(t1.reverse().is_palindrome(2, 11));

    let mut rng = SplitMix64(seed);
    let arr: Vec<u64> = (0..200).map(|_| rng.gen_range_usize(0, 3) as u64).collect();
    let d = ActedFusionSpineDeque::from_iter(CdfrFingerprintMonoid, 8, arr.iter().copied());
    for _ in 0..200 {
        let p = rng.gen_range_usize(0, 200);
        let q = rng.gen_range_usize(0, 200);
        let (lo, hi) = if p <= q { (p, q) } else { (q, p) };
        let sub = &arr[lo..hi];
        let is_pal = sub.iter().eq(sub.iter().rev());
        assert_eq!(d.is_palindrome(lo, hi), is_pal);
    }
    println!("[PASS] CDFR Dual Mersenne-Prime Fingerprint tests (equals, substring_equals, is_palindrome) passed!");
}

fn main() {
    run_affine_acted_fuzz(1000, 20_261_203);
    run_cdfr_fingerprint_ops(777);
}
