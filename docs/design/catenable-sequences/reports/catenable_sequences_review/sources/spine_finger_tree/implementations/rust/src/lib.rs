//! SpineFingerTree: Spine-Bootstrapped Measured Catenable Deque in Rust.
//!
//! Purely functional, thread-safe (`Arc`), zero-unsafe, zero-dependency
//! implementation improving Hinze-Paterson finger-tree catenation from
//! O(log min(n1, n2)) to O(log log min(n1, n2)) amortized (O(1) for equal
//! heights), while preserving O(1) amortized push/pop, O(1) monoidal measure,
//! and O(log min(i, n - i)) finger-search indexing and monoid-guided search.

use std::sync::Arc;

// ============================================================================
// Monoid Abstraction
// ============================================================================

/// Associative monoid `(identity, combine, measure_elem)` over element type `T`.
pub trait Monoid<T>: Clone {
    type Measure: Clone;

    fn identity(&self) -> Self::Measure;
    fn combine(&self, a: &Self::Measure, b: &Self::Measure) -> Self::Measure;
    fn measure_elem(&self, elem: &T) -> Self::Measure;
}

/// Built-in size monoid counting elements (`usize`).
#[derive(Clone, Copy, Debug, Default)]
pub struct SizeMonoid;

impl<T> Monoid<T> for SizeMonoid {
    type Measure = usize;

    #[inline]
    fn identity(&self) -> usize {
        0
    }
    #[inline]
    fn combine(&self, a: &usize, b: &usize) -> usize {
        a + b
    }
    #[inline]
    fn measure_elem(&self, _elem: &T) -> usize {
        1
    }
}

// ============================================================================
// Part 1: Non-Nested Hinze-Paterson Measured 2-3 Finger Tree (BaseFT)
// Uses `FTItem<V, T>` to avoid Rust infinite polymorphic monomorphization.
// ============================================================================

#[derive(Clone, Debug)]
enum FTItem<V, T> {
    Elem(V, T),
    Node2(V, Arc<FTItem<V, T>>, Arc<FTItem<V, T>>),
    Node3(V, Arc<FTItem<V, T>>, Arc<FTItem<V, T>>, Arc<FTItem<V, T>>),
}

impl<V: Clone, T> FTItem<V, T> {
    #[inline]
    fn measure(&self) -> &V {
        match self {
            FTItem::Elem(v, _) | FTItem::Node2(v, _, _) | FTItem::Node3(v, _, _, _) => v,
        }
    }

    fn into_children(&self) -> Vec<Arc<FTItem<V, T>>> {
        match self {
            FTItem::Node2(_, a, b) => vec![Arc::clone(a), Arc::clone(b)],
            FTItem::Node3(_, a, b, c) => vec![Arc::clone(a), Arc::clone(b), Arc::clone(c)],
            FTItem::Elem(_, _) => unreachable!("into_children called on Elem"),
        }
    }
}

#[derive(Clone, Debug)]
enum BaseFTInner<V, T> {
    Empty,
    Single(Arc<FTItem<V, T>>),
    Deep {
        measure: V,
        pr: Vec<Arc<FTItem<V, T>>>, // len 1..=4
        mid: Arc<BaseFTInner<V, T>>,
        sf: Vec<Arc<FTItem<V, T>>>, // len 1..=4
    },
}

/// Public persistent Hinze-Paterson measured 2-3 finger tree (used for spines & benchmarks).
#[derive(Clone, Debug)]
pub struct BaseFT<T, M: Monoid<T>> {
    root: Arc<BaseFTInner<M::Measure, T>>,
    monoid: M,
}

impl<T: Clone, M: Monoid<T>> BaseFT<T, M> {
    pub fn empty(monoid: M) -> Self {
        Self {
            root: Arc::new(BaseFTInner::Empty),
            monoid,
        }
    }

    pub fn is_empty(&self) -> bool {
        matches!(*self.root, BaseFTInner::Empty)
    }

    pub fn measure(&self) -> M::Measure {
        ft_measure(&self.root, &self.monoid)
    }

    pub fn push_left(&self, x: T) -> Self {
        let item = Arc::new(FTItem::Elem(self.monoid.measure_elem(&x), x));
        Self {
            root: ft_push_left(&self.root, item, &self.monoid),
            monoid: self.monoid.clone(),
        }
    }

    pub fn push_right(&self, x: T) -> Self {
        let item = Arc::new(FTItem::Elem(self.monoid.measure_elem(&x), x));
        Self {
            root: ft_push_right(&self.root, item, &self.monoid),
            monoid: self.monoid.clone(),
        }
    }

    pub fn pop_left(&self) -> Option<(T, Self)> {
        ft_pop_left(&self.root, &self.monoid).map(|(item, rest)| {
            let val = match item.as_ref() {
                FTItem::Elem(_, v) => v.clone(),
                _ => unreachable!(),
            };
            (
                val,
                Self {
                    root: rest,
                    monoid: self.monoid.clone(),
                },
            )
        })
    }

    pub fn pop_right(&self) -> Option<(Self, T)> {
        ft_pop_right(&self.root, &self.monoid).map(|(rest, item)| {
            let val = match item.as_ref() {
                FTItem::Elem(_, v) => v.clone(),
                _ => unreachable!(),
            };
            (
                Self {
                    root: rest,
                    monoid: self.monoid.clone(),
                },
                val,
            )
        })
    }

    pub fn concat(left: &Self, right: &Self) -> Self {
        Self {
            root: ft_app3(&left.root, Vec::new(), &right.root, &left.monoid),
            monoid: left.monoid.clone(),
        }
    }

    pub fn split<F>(&self, pred: F) -> (Self, Self)
    where
        F: Fn(&M::Measure) -> bool,
    {
        if self.is_empty() || !pred(&self.measure()) {
            return (self.clone(), Self::empty(self.monoid.clone()));
        }
        let (l, x, r) = ft_split_tree(&pred, &self.monoid.identity(), &self.root, &self.monoid);
        (
            Self {
                root: l,
                monoid: self.monoid.clone(),
            },
            Self {
                root: ft_push_left(&r, x, &self.monoid),
                monoid: self.monoid.clone(),
            },
        )
    }

    fn split_tree<F>(&self, pred: F) -> (Self, T, Self)
    where
        F: Fn(&M::Measure) -> bool,
    {
        let (l, x, r) = ft_split_tree(&pred, &self.monoid.identity(), &self.root, &self.monoid);
        let val = match x.as_ref() {
            FTItem::Elem(_, v) => v.clone(),
            _ => unreachable!(),
        };
        (
            Self {
                root: l,
                monoid: self.monoid.clone(),
            },
            val,
            Self {
                root: r,
                monoid: self.monoid.clone(),
            },
        )
    }

    pub fn to_vec(&self) -> Vec<T> {
        let mut out = Vec::new();
        ft_collect(&self.root, &mut out);
        out
    }
}

fn ft_measure<T, M: Monoid<T>>(tree: &BaseFTInner<M::Measure, T>, m: &M) -> M::Measure {
    match tree {
        BaseFTInner::Empty => m.identity(),
        BaseFTInner::Single(x) => x.measure().clone(),
        BaseFTInner::Deep { measure, .. } => measure.clone(),
    }
}

fn digit_measure<T, M: Monoid<T>>(digit: &[Arc<FTItem<M::Measure, T>>], m: &M) -> M::Measure {
    let mut acc = m.identity();
    for x in digit {
        acc = m.combine(&acc, x.measure());
    }
    acc
}

fn make_ft_deep<T, M: Monoid<T>>(
    pr: Vec<Arc<FTItem<M::Measure, T>>>,
    mid: Arc<BaseFTInner<M::Measure, T>>,
    sf: Vec<Arc<FTItem<M::Measure, T>>>,
    m: &M,
) -> Arc<BaseFTInner<M::Measure, T>> {
    let m_pr = digit_measure(&pr, m);
    let m_mid = ft_measure(&mid, m);
    let m_sf = digit_measure(&sf, m);
    let measure = m.combine(&m.combine(&m_pr, &m_mid), &m_sf);
    Arc::new(BaseFTInner::Deep {
        measure,
        pr,
        mid,
        sf,
    })
}

fn ft_node2<T, M: Monoid<T>>(
    a: Arc<FTItem<M::Measure, T>>,
    b: Arc<FTItem<M::Measure, T>>,
    m: &M,
) -> Arc<FTItem<M::Measure, T>> {
    let v = m.combine(a.measure(), b.measure());
    Arc::new(FTItem::Node2(v, a, b))
}

fn ft_node3<T, M: Monoid<T>>(
    a: Arc<FTItem<M::Measure, T>>,
    b: Arc<FTItem<M::Measure, T>>,
    c: Arc<FTItem<M::Measure, T>>,
    m: &M,
) -> Arc<FTItem<M::Measure, T>> {
    let v = m.combine(&m.combine(a.measure(), b.measure()), c.measure());
    Arc::new(FTItem::Node3(v, a, b, c))
}

fn ft_push_left<T, M: Monoid<T>>(
    tree: &Arc<BaseFTInner<M::Measure, T>>,
    x: Arc<FTItem<M::Measure, T>>,
    m: &M,
) -> Arc<BaseFTInner<M::Measure, T>> {
    match tree.as_ref() {
        BaseFTInner::Empty => Arc::new(BaseFTInner::Single(x)),
        BaseFTInner::Single(b) => make_ft_deep(vec![x], Arc::new(BaseFTInner::Empty), vec![Arc::clone(b)], m),
        BaseFTInner::Deep { pr, mid, sf, .. } => {
            if pr.len() < 4 {
                let mut new_pr = Vec::with_capacity(pr.len() + 1);
                new_pr.push(x);
                new_pr.extend(pr.iter().cloned());
                make_ft_deep(new_pr, Arc::clone(mid), sf.clone(), m)
            } else {
                let carry = ft_node3(Arc::clone(&pr[1]), Arc::clone(&pr[2]), Arc::clone(&pr[3]), m);
                let new_pr = vec![x, Arc::clone(&pr[0])];
                make_ft_deep(new_pr, ft_push_left(mid, carry, m), sf.clone(), m)
            }
        }
    }
}

fn ft_push_right<T, M: Monoid<T>>(
    tree: &Arc<BaseFTInner<M::Measure, T>>,
    x: Arc<FTItem<M::Measure, T>>,
    m: &M,
) -> Arc<BaseFTInner<M::Measure, T>> {
    match tree.as_ref() {
        BaseFTInner::Empty => Arc::new(BaseFTInner::Single(x)),
        BaseFTInner::Single(b) => make_ft_deep(vec![Arc::clone(b)], Arc::new(BaseFTInner::Empty), vec![x], m),
        BaseFTInner::Deep { pr, mid, sf, .. } => {
            if sf.len() < 4 {
                let mut new_sf = sf.clone();
                new_sf.push(x);
                make_ft_deep(pr.clone(), Arc::clone(mid), new_sf, m)
            } else {
                let carry = ft_node3(Arc::clone(&sf[0]), Arc::clone(&sf[1]), Arc::clone(&sf[2]), m);
                let new_sf = vec![Arc::clone(&sf[3]), x];
                make_ft_deep(pr.clone(), ft_push_right(mid, carry, m), new_sf, m)
            }
        }
    }
}

fn ft_from_digit<T, M: Monoid<T>>(
    digit: Vec<Arc<FTItem<M::Measure, T>>>,
    m: &M,
) -> Arc<BaseFTInner<M::Measure, T>> {
    let mut t = Arc::new(BaseFTInner::Empty);
    for x in digit {
        t = ft_push_right(&t, x, m);
    }
    t
}

fn ft_deep_left<T, M: Monoid<T>>(
    pr: Vec<Arc<FTItem<M::Measure, T>>>,
    mid: &Arc<BaseFTInner<M::Measure, T>>,
    sf: Vec<Arc<FTItem<M::Measure, T>>>,
    m: &M,
) -> Arc<BaseFTInner<M::Measure, T>> {
    if !pr.is_empty() {
        return make_ft_deep(pr, Arc::clone(mid), sf, m);
    }
    match ft_pop_left(mid, m) {
        None => ft_from_digit(sf, m),
        Some((nd, new_mid)) => make_ft_deep(nd.into_children(), new_mid, sf, m),
    }
}

fn ft_deep_right<T, M: Monoid<T>>(
    pr: Vec<Arc<FTItem<M::Measure, T>>>,
    mid: &Arc<BaseFTInner<M::Measure, T>>,
    sf: Vec<Arc<FTItem<M::Measure, T>>>,
    m: &M,
) -> Arc<BaseFTInner<M::Measure, T>> {
    if !sf.is_empty() {
        return make_ft_deep(pr, Arc::clone(mid), sf, m);
    }
    match ft_pop_right(mid, m) {
        None => ft_from_digit(pr, m),
        Some((new_mid, nd)) => make_ft_deep(pr, new_mid, nd.into_children(), m),
    }
}

fn ft_pop_left<T, M: Monoid<T>>(
    tree: &Arc<BaseFTInner<M::Measure, T>>,
    m: &M,
) -> Option<(Arc<FTItem<M::Measure, T>>, Arc<BaseFTInner<M::Measure, T>>)> {
    match tree.as_ref() {
        BaseFTInner::Empty => None,
        BaseFTInner::Single(x) => Some((Arc::clone(x), Arc::new(BaseFTInner::Empty))),
        BaseFTInner::Deep { pr, mid, sf, .. } => {
            let head = Arc::clone(&pr[0]);
            let rest = pr[1..].to_vec();
            Some((head, ft_deep_left(rest, mid, sf.clone(), m)))
        }
    }
}

fn ft_pop_right<T, M: Monoid<T>>(
    tree: &Arc<BaseFTInner<M::Measure, T>>,
    m: &M,
) -> Option<(Arc<BaseFTInner<M::Measure, T>>, Arc<FTItem<M::Measure, T>>)> {
    match tree.as_ref() {
        BaseFTInner::Empty => None,
        BaseFTInner::Single(x) => Some((Arc::new(BaseFTInner::Empty), Arc::clone(x))),
        BaseFTInner::Deep { pr, mid, sf, .. } => {
            let tail = Arc::clone(sf.last().unwrap());
            let rest = sf[..sf.len() - 1].to_vec();
            Some((ft_deep_right(pr.clone(), mid, rest, m), tail))
        }
    }
}

fn ft_group_nodes<T, M: Monoid<T>>(
    xs: Vec<Arc<FTItem<M::Measure, T>>>,
    m: &M,
) -> Vec<Arc<FTItem<M::Measure, T>>> {
    let n = xs.len();
    let mut out = Vec::new();
    let mut i = 0;
    while n - i > 4 {
        out.push(ft_node3(Arc::clone(&xs[i]), Arc::clone(&xs[i + 1]), Arc::clone(&xs[i + 2]), m));
        i += 3;
    }
    match n - i {
        2 => out.push(ft_node2(Arc::clone(&xs[i]), Arc::clone(&xs[i + 1]), m)),
        3 => out.push(ft_node3(Arc::clone(&xs[i]), Arc::clone(&xs[i + 1]), Arc::clone(&xs[i + 2]), m)),
        4 => {
            out.push(ft_node2(Arc::clone(&xs[i]), Arc::clone(&xs[i + 1]), m));
            out.push(ft_node2(Arc::clone(&xs[i + 2]), Arc::clone(&xs[i + 3]), m));
        }
        _ => unreachable!(),
    }
    out
}

fn ft_app3<T, M: Monoid<T>>(
    t1: &Arc<BaseFTInner<M::Measure, T>>,
    mid_xs: Vec<Arc<FTItem<M::Measure, T>>>,
    t2: &Arc<BaseFTInner<M::Measure, T>>,
    m: &M,
) -> Arc<BaseFTInner<M::Measure, T>> {
    match (t1.as_ref(), t2.as_ref()) {
        (BaseFTInner::Empty, _) => {
            let mut res = Arc::clone(t2);
            for x in mid_xs.into_iter().rev() {
                res = ft_push_left(&res, x, m);
            }
            res
        }
        (_, BaseFTInner::Empty) => {
            let mut res = Arc::clone(t1);
            for x in mid_xs {
                res = ft_push_right(&res, x, m);
            }
            res
        }
        (BaseFTInner::Single(x1), _) => {
            let mut res = Arc::clone(t2);
            for x in mid_xs.into_iter().rev() {
                res = ft_push_left(&res, x, m);
            }
            ft_push_left(&res, Arc::clone(x1), m)
        }
        (_, BaseFTInner::Single(x2)) => {
            let mut res = Arc::clone(t1);
            for x in mid_xs {
                res = ft_push_right(&res, x, m);
            }
            ft_push_right(&res, Arc::clone(x2), m)
        }
        (
            BaseFTInner::Deep { pr: pr1, mid: m1, sf: sf1, .. },
            BaseFTInner::Deep { pr: pr2, mid: m2, sf: sf2, .. },
        ) => {
            let mut comb = Vec::with_capacity(sf1.len() + mid_xs.len() + pr2.len());
            comb.extend(sf1.iter().cloned());
            comb.extend(mid_xs);
            comb.extend(pr2.iter().cloned());
            let new_mid = ft_app3(m1, ft_group_nodes(comb, m), m2, m);
            make_ft_deep(pr1.clone(), new_mid, sf2.clone(), m)
        }
    }
}

fn ft_split_digit<T, M: Monoid<T>, F: Fn(&M::Measure) -> bool>(
    pred: &F,
    acc: &M::Measure,
    digit: &[Arc<FTItem<M::Measure, T>>],
    m: &M,
) -> (Vec<Arc<FTItem<M::Measure, T>>>, Arc<FTItem<M::Measure, T>>, Vec<Arc<FTItem<M::Measure, T>>>) {
    let mut cur = acc.clone();
    for (i, x) in digit.iter().enumerate() {
        let nxt = m.combine(&cur, x.measure());
        if pred(&nxt) {
            return (digit[..i].to_vec(), Arc::clone(x), digit[i + 1..].to_vec());
        }
        cur = nxt;
    }
    let last = digit.len() - 1;
    (digit[..last].to_vec(), Arc::clone(&digit[last]), Vec::new())
}

fn ft_split_tree<T, M: Monoid<T>, F: Fn(&M::Measure) -> bool>(
    pred: &F,
    acc: &M::Measure,
    tree: &Arc<BaseFTInner<M::Measure, T>>,
    m: &M,
) -> (Arc<BaseFTInner<M::Measure, T>>, Arc<FTItem<M::Measure, T>>, Arc<BaseFTInner<M::Measure, T>>) {
    match tree.as_ref() {
        BaseFTInner::Single(x) => (
            Arc::new(BaseFTInner::Empty),
            Arc::clone(x),
            Arc::new(BaseFTInner::Empty),
        ),
        BaseFTInner::Deep { pr, mid, sf, .. } => {
            let vpr = m.combine(acc, &digit_measure(pr, m));
            if pred(&vpr) {
                let (l, x, r) = ft_split_digit(pred, acc, pr, m);
                return (ft_from_digit(l, m), x, ft_deep_left(r, mid, sf.clone(), m));
            }
            let vm = m.combine(&vpr, &ft_measure(mid, m));
            if pred(&vm) {
                let (ml, xs, mr) = ft_split_tree(pred, &vpr, mid, m);
                let acc_l = m.combine(&vpr, &ft_measure(&ml, m));
                let children = xs.into_children();
                let (l, x, r) = ft_split_digit(pred, &acc_l, &children, m);
                return (
                    ft_deep_right(pr.clone(), &ml, l, m),
                    x,
                    ft_deep_left(r, &mr, sf.clone(), m),
                );
            }
            let (l, x, r) = ft_split_digit(pred, &vm, sf, m);
            (ft_deep_right(pr.clone(), mid, l, m), x, ft_from_digit(r, m))
        }
        BaseFTInner::Empty => unreachable!("ft_split_tree on Empty"),
    }
}

fn ft_collect_item<V, T: Clone>(item: &FTItem<V, T>, out: &mut Vec<T>) {
    match item {
        FTItem::Elem(_, v) => out.push(v.clone()),
        FTItem::Node2(_, a, b) => {
            ft_collect_item(a, out);
            ft_collect_item(b, out);
        }
        FTItem::Node3(_, a, b, c) => {
            ft_collect_item(a, out);
            ft_collect_item(b, out);
            ft_collect_item(c, out);
        }
    }
}

fn ft_collect<V, T: Clone>(tree: &BaseFTInner<V, T>, out: &mut Vec<T>) {
    match tree {
        BaseFTInner::Empty => {}
        BaseFTInner::Single(x) => ft_collect_item(x, out),
        BaseFTInner::Deep { pr, mid, sf, .. } => {
            for x in pr {
                ft_collect_item(x, out);
            }
            ft_collect(mid, out);
            for x in sf {
                ft_collect_item(x, out);
            }
        }
    }
}

// ============================================================================
// Part 2: SpineFingerTree (O(log log min(n1, n2)) Catenation!)
// ============================================================================

#[derive(Clone, Debug)]
struct SpineMeasure<V> {
    levels: usize,
    size: usize,
    val: V,
}

#[derive(Clone, Debug)]
struct SpineMonoid<M> {
    user: M,
}

impl<T: Clone, M: Monoid<T>> Monoid<Level<T, M>> for SpineMonoid<M> {
    type Measure = SpineMeasure<M::Measure>;

    fn identity(&self) -> Self::Measure {
        SpineMeasure {
            levels: 0,
            size: 0,
            val: self.user.identity(),
        }
    }

    fn combine(&self, a: &Self::Measure, b: &Self::Measure) -> Self::Measure {
        SpineMeasure {
            levels: a.levels + b.levels,
            size: a.size + b.size,
            val: self.user.combine(&a.val, &b.val),
        }
    }

    fn measure_elem(&self, lvl: &Level<T, M>) -> Self::Measure {
        SpineMeasure {
            levels: 1,
            size: lvl.size,
            val: lvl.measure.clone(),
        }
    }
}

type Spine<T, M> = BaseFT<Level<T, M>, SpineMonoid<M>>;

#[derive(Clone, Debug)]
enum SNode<T: Clone, M: Monoid<T>> {
    Leaf {
        size: usize,
        measure: M::Measure,
        value: T,
    },
    Branch2 {
        _rank: usize,
        size: usize,
        measure: M::Measure,
        a: Arc<SNode<T, M>>,
        b: Arc<SNode<T, M>>,
    },
    Branch3 {
        _rank: usize,
        size: usize,
        measure: M::Measure,
        a: Arc<SNode<T, M>>,
        b: Arc<SNode<T, M>>,
        c: Arc<SNode<T, M>>,
    },
    Compound {
        rank: usize,
        size: usize,
        measure: M::Measure,
        r_spine: Spine<T, M>,
        l_spine: Spine<T, M>,
    },
}

impl<T: Clone, M: Monoid<T>> SNode<T, M> {
    #[inline]
    fn size(&self) -> usize {
        match self {
            SNode::Leaf { size, .. }
            | SNode::Branch2 { size, .. }
            | SNode::Branch3 { size, .. }
            | SNode::Compound { size, .. } => *size,
        }
    }

    #[inline]
    fn measure(&self) -> &M::Measure {
        match self {
            SNode::Leaf { measure, .. }
            | SNode::Branch2 { measure, .. }
            | SNode::Branch3 { measure, .. }
            | SNode::Compound { measure, .. } => measure,
        }
    }
}

#[derive(Clone, Debug)]
struct Level<T: Clone, M: Monoid<T>> {
    rank: usize,
    size: usize,
    measure: M::Measure,
    digit: Vec<Arc<SNode<T, M>>>, // len 1..=4
}

fn make_level<T: Clone, M: Monoid<T>>(
    rank: usize,
    digit: Vec<Arc<SNode<T, M>>>,
    u: &M,
) -> Level<T, M> {
    debug_assert!((1..=4).contains(&digit.len()));
    let mut size = 0;
    let mut measure = u.identity();
    for nd in &digit {
        size += nd.size();
        measure = u.combine(&measure, nd.measure());
    }
    Level {
        rank,
        size,
        measure,
        digit,
    }
}

fn make_branch2<T: Clone, M: Monoid<T>>(
    rank: usize,
    a: Arc<SNode<T, M>>,
    b: Arc<SNode<T, M>>,
    u: &M,
) -> Arc<SNode<T, M>> {
    let size = a.size() + b.size();
    let measure = u.combine(a.measure(), b.measure());
    Arc::new(SNode::Branch2 {
        _rank: rank,
        size,
        measure,
        a,
        b,
    })
}

fn make_branch3<T: Clone, M: Monoid<T>>(
    rank: usize,
    a: Arc<SNode<T, M>>,
    b: Arc<SNode<T, M>>,
    c: Arc<SNode<T, M>>,
    u: &M,
) -> Arc<SNode<T, M>> {
    let size = a.size() + b.size() + c.size();
    let measure = u.combine(&u.combine(a.measure(), b.measure()), c.measure());
    Arc::new(SNode::Branch3 {
        _rank: rank,
        size,
        measure,
        a,
        b,
        c,
    })
}

fn make_compound<T: Clone, M: Monoid<T>>(
    rank: usize,
    r_spine: Spine<T, M>,
    l_spine: Spine<T, M>,
    u: &M,
) -> Arc<SNode<T, M>> {
    let rm = r_spine.measure();
    let lm = l_spine.measure();
    debug_assert_eq!(rm.levels, rank);
    debug_assert_eq!(lm.levels, rank);
    Arc::new(SNode::Compound {
        rank,
        size: rm.size + lm.size,
        measure: u.combine(&rm.val, &lm.val),
        r_spine,
        l_spine,
    })
}

fn group_snodes<T: Clone, M: Monoid<T>>(
    rank: usize,
    nodes: &[Arc<SNode<T, M>>],
    u: &M,
) -> Vec<Arc<SNode<T, M>>> {
    let n = nodes.len();
    let mut out = Vec::new();
    let mut i = 0;
    while n - i > 4 {
        out.push(make_branch3(
            rank,
            Arc::clone(&nodes[i]),
            Arc::clone(&nodes[i + 1]),
            Arc::clone(&nodes[i + 2]),
            u,
        ));
        i += 3;
    }
    match n - i {
        2 => out.push(make_branch2(rank, Arc::clone(&nodes[i]), Arc::clone(&nodes[i + 1]), u)),
        3 => out.push(make_branch3(
            rank,
            Arc::clone(&nodes[i]),
            Arc::clone(&nodes[i + 1]),
            Arc::clone(&nodes[i + 2]),
            u,
        )),
        4 => {
            out.push(make_branch2(rank, Arc::clone(&nodes[i]), Arc::clone(&nodes[i + 1]), u));
            out.push(make_branch2(rank, Arc::clone(&nodes[i + 2]), Arc::clone(&nodes[i + 3]), u));
        }
        _ => unreachable!(),
    }
    out
}

fn unpack_snode<T: Clone, M: Monoid<T>>(node: &SNode<T, M>, u: &M) -> Vec<Arc<SNode<T, M>>> {
    match node {
        SNode::Branch2 { a, b, .. } => vec![Arc::clone(a), Arc::clone(b)],
        SNode::Branch3 { a, b, c, .. } => vec![Arc::clone(a), Arc::clone(b), Arc::clone(c)],
        SNode::Compound {
            rank,
            r_spine,
            l_spine,
            ..
        } => {
            let (lvl_r, r_rest) = r_spine.pop_left().unwrap();
            let (l_rest, lvl_l) = l_spine.pop_right().unwrap();
            let mut out = lvl_r.digit;
            if *rank > 1 {
                out.push(make_compound(*rank - 1, r_rest, l_rest, u));
            }
            out.extend(lvl_l.digit);
            out
        }
        SNode::Leaf { .. } => unreachable!("unpack_snode on Leaf"),
    }
}

fn split_for_regrow<T: Clone, M: Monoid<T>>(
    rank: usize,
    comb: &[Arc<SNode<T, M>>],
    u: &M,
) -> (Level<T, M>, Vec<Arc<SNode<T, M>>>, Level<T, M>) {
    let n = comb.len();
    if n == 5 {
        (
            make_level(rank, comb[..1].to_vec(), u),
            comb[1..3].to_vec(),
            make_level(rank, comb[3..].to_vec(), u),
        )
    } else {
        (
            make_level(rank, comb[..2].to_vec(), u),
            comb[2..n - 2].to_vec(),
            make_level(rank, comb[n - 2..].to_vec(), u),
        )
    }
}

fn spine_push_left_high<T: Clone, M: Monoid<T>>(
    l_high: &Spine<T, M>,
    top: &[Arc<SNode<T, M>>],
    r_spine: &Spine<T, M>,
    h: usize,
    nd: Arc<SNode<T, M>>,
    sp_m: &SpineMonoid<M>,
) -> (Spine<T, M>, Vec<Arc<SNode<T, M>>>, Spine<T, M>, usize) {
    let u = &sp_m.user;
    match l_high.pop_left() {
        None => {
            if top.len() < 4 {
                let mut nt = Vec::with_capacity(top.len() + 1);
                nt.push(nd);
                nt.extend(top.iter().cloned());
                (BaseFT::empty(sp_m.clone()), nt, r_spine.clone(), h)
            } else {
                let nl = BaseFT::empty(sp_m.clone())
                    .push_left(make_level(h, vec![nd, Arc::clone(&top[0])], u));
                let nt = vec![make_branch2(h + 1, Arc::clone(&top[1]), Arc::clone(&top[2]), u)];
                let nr = r_spine.push_left(make_level(h, vec![Arc::clone(&top[3])], u));
                (nl, nt, nr, h + 1)
            }
        }
        Some((lvl, l_rest)) => {
            if lvl.digit.len() < 4 {
                let mut d = Vec::with_capacity(lvl.digit.len() + 1);
                d.push(nd);
                d.extend(lvl.digit);
                (l_rest.push_left(make_level(lvl.rank, d, u)), top.to_vec(), r_spine.clone(), h)
            } else {
                let keep = make_level(lvl.rank, vec![nd, Arc::clone(&lvl.digit[0])], u);
                let carry = make_branch3(
                    lvl.rank + 1,
                    Arc::clone(&lvl.digit[1]),
                    Arc::clone(&lvl.digit[2]),
                    Arc::clone(&lvl.digit[3]),
                    u,
                );
                let (nr_l, nt, nr, nh) = spine_push_left_high(&l_rest, top, r_spine, h, carry, sp_m);
                (nr_l.push_left(keep), nt, nr, nh)
            }
        }
    }
}

fn spine_push_right_high<T: Clone, M: Monoid<T>>(
    l_spine: &Spine<T, M>,
    top: &[Arc<SNode<T, M>>],
    r_high: &Spine<T, M>,
    h: usize,
    nd: Arc<SNode<T, M>>,
    sp_m: &SpineMonoid<M>,
) -> (Spine<T, M>, Vec<Arc<SNode<T, M>>>, Spine<T, M>, usize) {
    let u = &sp_m.user;
    match r_high.pop_right() {
        None => {
            if top.len() < 4 {
                let mut nt = top.to_vec();
                nt.push(nd);
                (l_spine.clone(), nt, BaseFT::empty(sp_m.clone()), h)
            } else {
                let nl = l_spine.push_right(make_level(h, vec![Arc::clone(&top[0])], u));
                let nt = vec![make_branch2(h + 1, Arc::clone(&top[1]), Arc::clone(&top[2]), u)];
                let nr = BaseFT::empty(sp_m.clone())
                    .push_right(make_level(h, vec![Arc::clone(&top[3]), nd], u));
                (nl, nt, nr, h + 1)
            }
        }
        Some((r_rest, lvl)) => {
            if lvl.digit.len() < 4 {
                let mut d = lvl.digit;
                d.push(nd);
                (l_spine.clone(), top.to_vec(), r_rest.push_right(make_level(lvl.rank, d, u)), h)
            } else {
                let keep = make_level(lvl.rank, vec![Arc::clone(&lvl.digit[3]), nd], u);
                let carry = make_branch3(
                    lvl.rank + 1,
                    Arc::clone(&lvl.digit[0]),
                    Arc::clone(&lvl.digit[1]),
                    Arc::clone(&lvl.digit[2]),
                    u,
                );
                let (nl, nt, nr_r, nh) = spine_push_right_high(l_spine, top, &r_rest, h, carry, sp_m);
                (nl, nt, nr_r.push_right(keep), nh)
            }
        }
    }
}

fn spine_pop_left_high<T: Clone, M: Monoid<T>>(
    l_high: &Spine<T, M>,
    top: &[Arc<SNode<T, M>>],
    r_spine: &Spine<T, M>,
    h: usize,
    sp_m: &SpineMonoid<M>,
) -> (Arc<SNode<T, M>>, Spine<T, M>, Vec<Arc<SNode<T, M>>>, Spine<T, M>, usize) {
    let u = &sp_m.user;
    match l_high.pop_left() {
        None => {
            if top.len() > 1 {
                (
                    Arc::clone(&top[0]),
                    BaseFT::empty(sp_m.clone()),
                    top[1..].to_vec(),
                    r_spine.clone(),
                    h,
                )
            } else {
                let popped = Arc::clone(&top[0]);
                if h == 0 {
                    (popped, BaseFT::empty(sp_m.clone()), Vec::new(), BaseFT::empty(sp_m.clone()), 0)
                } else {
                    let (lvl_r, new_r) = r_spine.pop_left().unwrap();
                    (popped, BaseFT::empty(sp_m.clone()), lvl_r.digit, new_r, h - 1)
                }
            }
        }
        Some((lvl, l_rest)) => {
            if lvl.digit.len() > 1 {
                let head = Arc::clone(&lvl.digit[0]);
                let new_lvl = make_level(lvl.rank, lvl.digit[1..].to_vec(), u);
                (head, l_rest.push_left(new_lvl), top.to_vec(), r_spine.clone(), h)
            } else {
                let head = Arc::clone(&lvl.digit[0]);
                let (borrowed, mut new_rest, mut new_top, mut new_r, mut new_h) =
                    spine_pop_left_high(&l_rest, top, r_spine, h, sp_m);
                let unpacked = unpack_snode(&borrowed, u);
                if new_h == lvl.rank {
                    let mut comb = unpacked;
                    comb.extend(new_top);
                    if comb.len() <= 4 {
                        return (head, BaseFT::empty(sp_m.clone()), comb, new_r, new_h);
                    }
                    let (ld, mid, rd) = split_for_regrow(lvl.rank, &comb, u);
                    let reg_top = group_snodes(lvl.rank + 1, &mid, u);
                    return (
                        head,
                        BaseFT::empty(sp_m.clone()).push_left(ld),
                        reg_top,
                        new_r.push_left(rd),
                        lvl.rank + 1,
                    );
                }
                if unpacked.len() <= 4 {
                    let new_lvl = make_level(lvl.rank, unpacked, u);
                    (head, new_rest.push_left(new_lvl), new_top, new_r, new_h)
                } else {
                    let keep = make_level(lvl.rank, unpacked[..2].to_vec(), u);
                    let brs = group_snodes(lvl.rank + 1, &unpacked[2..], u);
                    for br in brs.into_iter().rev() {
                        let res = spine_push_left_high(&new_rest, &new_top, &new_r, new_h, br, sp_m);
                        new_rest = res.0;
                        new_top = res.1;
                        new_r = res.2;
                        new_h = res.3;
                    }
                    (head, new_rest.push_left(keep), new_top, new_r, new_h)
                }
            }
        }
    }
}

fn spine_pop_right_high<T: Clone, M: Monoid<T>>(
    l_spine: &Spine<T, M>,
    top: &[Arc<SNode<T, M>>],
    r_high: &Spine<T, M>,
    h: usize,
    sp_m: &SpineMonoid<M>,
) -> (Spine<T, M>, Vec<Arc<SNode<T, M>>>, Spine<T, M>, usize, Arc<SNode<T, M>>) {
    let u = &sp_m.user;
    match r_high.pop_right() {
        None => {
            if top.len() > 1 {
                (
                    l_spine.clone(),
                    top[..top.len() - 1].to_vec(),
                    BaseFT::empty(sp_m.clone()),
                    h,
                    Arc::clone(top.last().unwrap()),
                )
            } else {
                let popped = Arc::clone(&top[0]);
                if h == 0 {
                    (BaseFT::empty(sp_m.clone()), Vec::new(), BaseFT::empty(sp_m.clone()), 0, popped)
                } else {
                    let (new_l, lvl_l) = l_spine.pop_right().unwrap();
                    (new_l, lvl_l.digit, BaseFT::empty(sp_m.clone()), h - 1, popped)
                }
            }
        }
        Some((r_rest, lvl)) => {
            if lvl.digit.len() > 1 {
                let tail = Arc::clone(lvl.digit.last().unwrap());
                let new_lvl = make_level(lvl.rank, lvl.digit[..lvl.digit.len() - 1].to_vec(), u);
                (l_spine.clone(), top.to_vec(), r_rest.push_right(new_lvl), h, tail)
            } else {
                let tail = Arc::clone(&lvl.digit[0]);
                let (mut new_l, mut new_top, mut new_rest, mut new_h, borrowed) =
                    spine_pop_right_high(l_spine, top, &r_rest, h, sp_m);
                let unpacked = unpack_snode(&borrowed, u);
                if new_h == lvl.rank {
                    let mut comb = new_top;
                    comb.extend(unpacked);
                    if comb.len() <= 4 {
                        return (new_l, comb, BaseFT::empty(sp_m.clone()), new_h, tail);
                    }
                    let (ld, mid, rd) = split_for_regrow(lvl.rank, &comb, u);
                    let reg_top = group_snodes(lvl.rank + 1, &mid, u);
                    return (
                        new_l.push_right(ld),
                        reg_top,
                        BaseFT::empty(sp_m.clone()).push_right(rd),
                        lvl.rank + 1,
                        tail,
                    );
                }
                if unpacked.len() <= 4 {
                    let new_lvl = make_level(lvl.rank, unpacked, u);
                    (new_l, new_top, new_rest.push_right(new_lvl), new_h, tail)
                } else {
                    let n = unpacked.len();
                    let keep = make_level(lvl.rank, unpacked[n - 2..].to_vec(), u);
                    let brs = group_snodes(lvl.rank + 1, &unpacked[..n - 2], u);
                    for br in brs {
                        let res = spine_push_right_high(&new_l, &new_top, &new_rest, new_h, br, sp_m);
                        new_l = res.0;
                        new_top = res.1;
                        new_rest = res.2;
                        new_h = res.3;
                    }
                    (new_l, new_top, new_rest.push_right(keep), new_h, tail)
                }
            }
        }
    }
}

/// Fully persistent measured catenable deque with O(log log min(n1, n2)) catenation.
#[derive(Clone, Debug)]
pub struct SpineFingerTree<T: Clone, M: Monoid<T>> {
    l_spine: Spine<T, M>,
    top: Vec<Arc<SNode<T, M>>>,
    r_spine: Spine<T, M>,
    height: usize,
    size: usize,
    measure: M::Measure,
    sp_monoid: SpineMonoid<M>,
}

impl<T: Clone, M: Monoid<T>> SpineFingerTree<T, M> {
    fn from_parts(
        l_spine: Spine<T, M>,
        top: Vec<Arc<SNode<T, M>>>,
        r_spine: Spine<T, M>,
        height: usize,
        sp_monoid: SpineMonoid<M>,
    ) -> Self {
        let u = &sp_monoid.user;
        let lm = l_spine.measure();
        let rm = r_spine.measure();
        let mut ts = 0;
        let mut tm = u.identity();
        for nd in &top {
            ts += nd.size();
            tm = u.combine(&tm, nd.measure());
        }
        let size = lm.size + ts + rm.size;
        let measure = u.combine(&u.combine(&lm.val, &tm), &rm.val);
        Self {
            l_spine,
            top,
            r_spine,
            height,
            size,
            measure,
            sp_monoid,
        }
    }

    pub fn empty(monoid: M) -> Self {
        let sp_monoid = SpineMonoid { user: monoid };
        Self::from_parts(
            BaseFT::empty(sp_monoid.clone()),
            Vec::new(),
            BaseFT::empty(sp_monoid.clone()),
            0,
            sp_monoid,
        )
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.size
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.size == 0
    }

    #[inline]
    pub fn height(&self) -> usize {
        self.height
    }

    #[inline]
    pub fn measure(&self) -> &M::Measure {
        &self.measure
    }

    pub fn push_left(&self, x: T) -> Self {
        let leaf = Arc::new(SNode::Leaf {
            size: 1,
            measure: self.sp_monoid.user.measure_elem(&x),
            value: x,
        });
        let (nl, nt, nr, nh) =
            spine_push_left_high(&self.l_spine, &self.top, &self.r_spine, self.height, leaf, &self.sp_monoid);
        Self::from_parts(nl, nt, nr, nh, self.sp_monoid.clone())
    }

    pub fn push_right(&self, x: T) -> Self {
        let leaf = Arc::new(SNode::Leaf {
            size: 1,
            measure: self.sp_monoid.user.measure_elem(&x),
            value: x,
        });
        let (nl, nt, nr, nh) =
            spine_push_right_high(&self.l_spine, &self.top, &self.r_spine, self.height, leaf, &self.sp_monoid);
        Self::from_parts(nl, nt, nr, nh, self.sp_monoid.clone())
    }

    pub fn pop_left(&self) -> Option<(T, Self)> {
        if self.is_empty() {
            return None;
        }
        let (leaf, nl, nt, nr, nh) =
            spine_pop_left_high(&self.l_spine, &self.top, &self.r_spine, self.height, &self.sp_monoid);
        let val = match leaf.as_ref() {
            SNode::Leaf { value, .. } => value.clone(),
            _ => unreachable!(),
        };
        Some((val, Self::from_parts(nl, nt, nr, nh, self.sp_monoid.clone())))
    }

    pub fn pop_right(&self) -> Option<(Self, T)> {
        if self.is_empty() {
            return None;
        }
        let (nl, nt, nr, nh, leaf) =
            spine_pop_right_high(&self.l_spine, &self.top, &self.r_spine, self.height, &self.sp_monoid);
        let val = match leaf.as_ref() {
            SNode::Leaf { value, .. } => value.clone(),
            _ => unreachable!(),
        };
        Some((Self::from_parts(nl, nt, nr, nh, self.sp_monoid.clone()), val))
    }

    /// O(log log min(n1, n2)) amortized catenation (O(1) worst-case when heights match).
    pub fn concat(left: &Self, right: &Self) -> Self {
        if left.is_empty() {
            return right.clone();
        }
        if right.is_empty() {
            return left.clone();
        }
        let sp_m = &left.sp_monoid;
        let u = &sp_m.user;
        let h1 = left.height;
        let h2 = right.height;

        if h1 == h2 {
            let mut mid_nodes = left.top.clone();
            if h1 > 0 {
                mid_nodes.push(make_compound(h1, left.r_spine.clone(), right.l_spine.clone(), u));
            }
            mid_nodes.extend(right.top.iter().cloned());
            if mid_nodes.len() <= 4 {
                return Self::from_parts(left.l_spine.clone(), mid_nodes, right.r_spine.clone(), h1, sp_m.clone());
            }
            let (ld, mid, rd) = split_for_regrow(h1, &mid_nodes, u);
            let new_top = group_snodes(h1 + 1, &mid, u);
            return Self::from_parts(
                left.l_spine.push_right(ld),
                new_top,
                right.r_spine.push_left(rd),
                h1 + 1,
                sp_m.clone(),
            );
        }

        if h1 < h2 {
            let (l2_low, l2_high) = right.l_spine.split(|m| m.levels > h1);
            let mut push_list = left.top.clone();
            if h1 > 0 {
                push_list.push(make_compound(h1, left.r_spine.clone(), l2_low, u));
            }
            let (mut cur_lh, mut cur_top, mut cur_r, mut cur_h) =
                (l2_high, right.top.clone(), right.r_spine.clone(), h2);
            for nd in push_list.into_iter().rev() {
                let res = spine_push_left_high(&cur_lh, &cur_top, &cur_r, cur_h, nd, sp_m);
                cur_lh = res.0;
                cur_top = res.1;
                cur_r = res.2;
                cur_h = res.3;
            }
            return Self::from_parts(BaseFT::concat(&left.l_spine, &cur_lh), cur_top, cur_r, cur_h, sp_m.clone());
        }

        // h1 > h2
        let (r1_high, r1_low) = left.r_spine.split(|m| m.levels > (h1 - h2));
        let mut push_list = Vec::new();
        if h2 > 0 {
            push_list.push(make_compound(h2, r1_low, right.l_spine.clone(), u));
        }
        push_list.extend(right.top.iter().cloned());
        let (mut cur_l, mut cur_top, mut cur_rh, mut cur_h) =
            (left.l_spine.clone(), left.top.clone(), r1_high, h1);
        for nd in push_list {
            let res = spine_push_right_high(&cur_l, &cur_top, &cur_rh, cur_h, nd, sp_m);
            cur_l = res.0;
            cur_top = res.1;
            cur_rh = res.2;
            cur_h = res.3;
        }
        Self::from_parts(cur_l, cur_top, BaseFT::concat(&cur_rh, &right.r_spine), cur_h, sp_m.clone())
    }

    /// O(log min(i, n - i)) finger-search random access.
    pub fn get(&self, idx: usize) -> Option<T> {
        if idx >= self.size {
            return None;
        }
        let l_sz = self.l_spine.measure().size;
        if idx < l_sz {
            let (lp, lvl, _) = self.l_spine.split_tree(|m| m.size > idx);
            return Some(index_in_digit(idx - lp.measure().size, &lvl.digit));
        }
        let mut rem = idx - l_sz;
        for nd in &self.top {
            if rem < nd.size() {
                return Some(index_in_node(rem, nd));
            }
            rem -= nd.size();
        }
        let (lp, lvl, _) = self.r_spine.split_tree(|m| m.size > rem);
        Some(index_in_digit(rem - lp.measure().size, &lvl.digit))
    }

    /// O(log min(i, n - i)) monoid-guided finger search for the first element where `pred` flips True.
    pub fn find_first<F>(&self, pred: F) -> Option<T>
    where
        F: Fn(&M::Measure) -> bool,
    {
        if self.is_empty() || !pred(&self.measure) {
            return None;
        }
        let u = &self.sp_monoid.user;
        let lm = self.l_spine.measure().val;
        if pred(&lm) {
            let (lp, lvl, _) = self.l_spine.split_tree(|m| pred(&m.val));
            return Some(find_in_digit(&pred, lp.measure().val, &lvl.digit, u));
        }
        let mut cur = lm;
        for nd in &self.top {
            let nxt = u.combine(&cur, nd.measure());
            if pred(&nxt) {
                return Some(find_in_node(&pred, cur, nd, u));
            }
            cur = nxt;
        }
        let cur_ref = cur.clone();
        let (lp, lvl, _) = self.r_spine.split_tree(|m| pred(&u.combine(&cur_ref, &m.val)));
        let acc = u.combine(&cur, &lp.measure().val);
        Some(find_in_digit(&pred, acc, &lvl.digit, u))
    }

    pub fn to_vec(&self) -> Vec<T> {
        let mut out = Vec::with_capacity(self.size);
        for lvl in self.l_spine.to_vec() {
            for nd in &lvl.digit {
                emit_snode(nd, &mut out);
            }
        }
        for nd in &self.top {
            emit_snode(nd, &mut out);
        }
        for lvl in self.r_spine.to_vec() {
            for nd in &lvl.digit {
                emit_snode(nd, &mut out);
            }
        }
        out
    }
}

fn index_in_digit<T: Clone, M: Monoid<T>>(mut idx: usize, digit: &[Arc<SNode<T, M>>]) -> T {
    for nd in digit {
        if idx < nd.size() {
            return index_in_node(idx, nd);
        }
        idx -= nd.size();
    }
    unreachable!("index_in_digit out of bounds")
}

fn index_in_node<T: Clone, M: Monoid<T>>(mut idx: usize, node: &SNode<T, M>) -> T {
    match node {
        SNode::Leaf { value, .. } => value.clone(),
        SNode::Branch2 { a, b, .. } => {
            if idx < a.size() {
                index_in_node(idx, a)
            } else {
                index_in_node(idx - a.size(), b)
            }
        }
        SNode::Branch3 { a, b, c, .. } => {
            let sa = a.size();
            if idx < sa {
                index_in_node(idx, a)
            } else if idx < sa + b.size() {
                index_in_node(idx - sa, b)
            } else {
                index_in_node(idx - sa - b.size(), c)
            }
        }
        SNode::Compound { r_spine, l_spine, .. } => {
            let r_sz = r_spine.measure().size;
            if idx < r_sz {
                let (lp, lvl, _) = r_spine.split_tree(|m| m.size > idx);
                index_in_digit(idx - lp.measure().size, &lvl.digit)
            } else {
                idx -= r_sz;
                let (lp, lvl, _) = l_spine.split_tree(|m| m.size > idx);
                index_in_digit(idx - lp.measure().size, &lvl.digit)
            }
        }
    }
}

fn find_in_digit<T: Clone, M: Monoid<T>, F: Fn(&M::Measure) -> bool>(
    pred: &F,
    mut acc: M::Measure,
    digit: &[Arc<SNode<T, M>>],
    u: &M,
) -> T {
    for nd in digit {
        let nxt = u.combine(&acc, nd.measure());
        if pred(&nxt) {
            return find_in_node(pred, acc, nd, u);
        }
        acc = nxt;
    }
    unreachable!("find_in_digit: predicate did not flip")
}

fn find_in_node<T: Clone, M: Monoid<T>, F: Fn(&M::Measure) -> bool>(
    pred: &F,
    acc: M::Measure,
    node: &SNode<T, M>,
    u: &M,
) -> T {
    match node {
        SNode::Leaf { value, .. } => value.clone(),
        SNode::Branch2 { a, b, .. } => {
            let nxt = u.combine(&acc, a.measure());
            if pred(&nxt) {
                find_in_node(pred, acc, a, u)
            } else {
                find_in_node(pred, nxt, b, u)
            }
        }
        SNode::Branch3 { a, b, c, .. } => {
            let n1 = u.combine(&acc, a.measure());
            if pred(&n1) {
                return find_in_node(pred, acc, a, u);
            }
            let n2 = u.combine(&n1, b.measure());
            if pred(&n2) {
                find_in_node(pred, n1, b, u)
            } else {
                find_in_node(pred, n2, c, u)
            }
        }
        SNode::Compound { r_spine, l_spine, .. } => {
            let vr = u.combine(&acc, &r_spine.measure().val);
            if pred(&vr) {
                let acc_ref = acc.clone();
                let (lp, lvl, _) = r_spine.split_tree(|m| pred(&u.combine(&acc_ref, &m.val)));
                find_in_digit(pred, u.combine(&acc, &lp.measure().val), &lvl.digit, u)
            } else {
                let vr_ref = vr.clone();
                let (lp, lvl, _) = l_spine.split_tree(|m| pred(&u.combine(&vr_ref, &m.val)));
                find_in_digit(pred, u.combine(&vr, &lp.measure().val), &lvl.digit, u)
            }
        }
    }
}

fn emit_snode<T: Clone, M: Monoid<T>>(node: &SNode<T, M>, out: &mut Vec<T>) {
    match node {
        SNode::Leaf { value, .. } => out.push(value.clone()),
        SNode::Branch2 { a, b, .. } => {
            emit_snode(a, out);
            emit_snode(b, out);
        }
        SNode::Branch3 { a, b, c, .. } => {
            emit_snode(a, out);
            emit_snode(b, out);
            emit_snode(c, out);
        }
        SNode::Compound { r_spine, l_spine, .. } => {
            for lvl in r_spine.to_vec() {
                for nd in &lvl.digit {
                    emit_snode(nd, out);
                }
            }
            for lvl in l_spine.to_vec() {
                for nd in &lvl.digit {
                    emit_snode(nd, out);
                }
            }
        }
    }
}
