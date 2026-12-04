"""A small editable-document example; run ``python3 code/demo.py``."""

from residual_rope import Arena, Action, MARK, tokenize, render_tokens


def main() -> None:
    arena = Arena()
    source = arena.from_tokens(tokenize("alpha|secret|omega"))
    arena.stats.reset()
    public = source.transform(Action.O)
    private = source.transform(Action.H)
    print("Source:             ", render_tokens(source))
    print("Outside markers:    ", render_tokens(public))
    print("Inside markers:     ", render_tokens(private))
    print("Transform node work:", arena.stats.node_allocations, "allocations")

    edited = public.insert(5, tokenize("+|draft|+"))
    print("Edited public view: ", render_tokens(edited))
    print("Filter edited view: ", render_tokens(edited.transform(Action.O)))
    print("Retained source:    ", render_tokens(source))

    _, suffix = source.split(6)
    print("Split suffix:       ", render_tokens(suffix))
    print("Suffix fresh filter:", render_tokens(suffix.transform(Action.O)))

    payload = object()
    objects = arena.from_tokens((payload, MARK, "hidden"))
    assert objects.transform(Action.O).get(0) is payload
    empty = source.transform(Action.Z)
    print("Erased reachable:   ", empty.reachable_counts())
    assert empty.reachable_counts()["plain_nodes"] == 0


if __name__ == "__main__":
    main()
