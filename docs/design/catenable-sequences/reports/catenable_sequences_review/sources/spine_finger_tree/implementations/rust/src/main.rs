//! Self-contained 2,000-step persistent fuzz test and catenation scaling
//! benchmark for SpineFingerTree in Rust. Run with:
//!   cargo run --release

use spine_finger_tree::{BaseFT, Monoid, SizeMonoid, SpineFingerTree};
use std::time::Instant;

#[derive(Clone, Copy)]
struct SizeSumMonoid;

impl Monoid<i64> for SizeSumMonoid {
    type Measure = (usize, i64);

    fn identity(&self) -> (usize, i64) {
        (0, 0)
    }
    fn combine(&self, a: &(usize, i64), b: &(usize, i64)) -> (usize, i64) {
        (a.0 + b.0, a.1 + b.1)
    }
    fn measure_elem(&self, elem: &i64) -> (usize, i64) {
        (1, *elem)
    }
}

struct XorShift64(u64);

impl XorShift64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

fn run_fuzz(steps: usize) {
    let mut rng = XorShift64(20261203);
    let mut pool: Vec<(SpineFingerTree<i64, SizeSumMonoid>, Vec<i64>)> = (0..14)
        .map(|_| (SpineFingerTree::empty(SizeSumMonoid), Vec::new()))
        .collect();
    let mut snapshots = Vec::new();

    for step in 0..steps {
        let op = rng.next() % 100;
        let idx = (rng.next() as usize) % pool.len();
        let idx2 = (rng.next() as usize) % pool.len();
        let val = ((rng.next() % 50) + 1) as i64;

        let (mut t, mut r) = pool[idx].clone();
        if op < 24 {
            t = t.push_left(val);
            r.insert(0, val);
        } else if op < 48 {
            t = t.push_right(val);
            r.push(val);
        } else if op < 65 && !r.is_empty() {
            let (v, nt) = t.pop_left().unwrap();
            assert_eq!(v, r.remove(0), "step {step} pop_left mismatch");
            t = nt;
        } else if op < 82 && !r.is_empty() {
            let (nt, v) = t.pop_right().unwrap();
            assert_eq!(v, r.pop().unwrap(), "step {step} pop_right mismatch");
            t = nt;
        } else if op < 96 {
            let (t2, r2) = &pool[idx2];
            if r.len() + r2.len() <= 1000 {
                t = SpineFingerTree::concat(&t, t2);
                r.extend_from_slice(r2);
            }
        } else {
            pool[idx2] = (t.clone(), r.clone());
        }

        assert_eq!(t.len(), r.len());
        let expected_sum: i64 = r.iter().sum();
        assert_eq!(*t.measure(), (r.len(), expected_sum));
        assert_eq!(t.to_vec(), r);

        if !r.is_empty() {
            for ci in [0, r.len() / 2, r.len() - 1] {
                assert_eq!(t.get(ci), Some(r[ci]), "step {step} get({ci}) mismatch");
            }
            let target = ((rng.next() % (expected_sum as u64)) + 1) as i64;
            let got = t.find_first(|m| m.1 >= target);
            let mut acc = 0;
            let mut exp = None;
            for &x in &r {
                acc += x;
                if acc >= target {
                    exp = Some(x);
                    break;
                }
            }
            assert_eq!(got, exp, "step {step} find_first mismatch");
        }

        pool[idx] = (t, r);
        if step % 100 == 0 {
            snapshots.push(pool[idx].clone());
        }
    }

    for (st, sr) in snapshots {
        assert_eq!(st.to_vec(), sr);
    }
    println!("[PASS] {steps}-step Rust persistent fuzz test passed with zero discrepancies!");
}

fn run_benchmarks() {
    println!("\n=== Rust Catenation Scaling: SpineFingerTree O(log log n) vs. Hinze-Paterson O(log n) ===");
    println!("{:>8} | {:>14} | {:>16} | {:>8} | {:>11}", "log2(n1)", "HP Concat(ns)", "Spine Concat(ns)", "Speedup", "Equal-H(ns)");
    println!("{}", "-".repeat(70));

    let mut hp_cur = BaseFT::empty(SizeMonoid).push_right(1u8);
    let mut sp_cur = SpineFingerTree::empty(SizeMonoid).push_right(1u8);
    let mut hp_levels = vec![None; 61];
    let mut sp_levels = vec![None; 61];
    hp_levels[0] = Some(hp_cur.clone());
    sp_levels[0] = Some(sp_cur.clone());

    for k in 1..=60 {
        hp_cur = BaseFT::concat(&hp_cur, &hp_cur);
        sp_cur = SpineFingerTree::concat(&sp_cur, &sp_cur);
        hp_levels[k] = Some(hp_cur.clone());
        sp_levels[k] = Some(sp_cur.clone());
    }

    for k in [8usize, 16, 24, 30] {
        let hp_s = hp_levels[k].as_ref().unwrap();
        let hp_b = hp_levels[2 * k].as_ref().unwrap();
        let sp_s = sp_levels[k].as_ref().unwrap();
        let sp_b = sp_levels[2 * k].as_ref().unwrap();
        let reps = 2000u32;

        let t0 = Instant::now();
        for _ in 0..reps {
            let _ = BaseFT::concat(hp_s, hp_b);
        }
        let hp_ns = t0.elapsed().as_nanos() as f64 / reps as f64;

        let t0 = Instant::now();
        for _ in 0..reps {
            let _ = SpineFingerTree::concat(sp_s, sp_b);
        }
        let sp_ns = t0.elapsed().as_nanos() as f64 / reps as f64;

        let t0 = Instant::now();
        for _ in 0..reps {
            let _ = SpineFingerTree::concat(sp_s, sp_s);
        }
        let eq_ns = t0.elapsed().as_nanos() as f64 / reps as f64;

        println!(
            "{:>8} | {:>14.1} | {:>16.1} | {:>7.2}x | {:>11.1}",
            k,
            hp_ns,
            sp_ns,
            hp_ns / sp_ns,
            eq_ns
        );
    }
}

fn main() {
    run_fuzz(2000);
    run_benchmarks();
}
