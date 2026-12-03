# Independent checker for degree-six Chebotarev disagreement densities.
# Run with GAP and its TransGrp package: gap -q --quitonbreak sextic_gap.g
# Output coordinates always mean [fixed-point mismatch, cycle-type mismatch].
#
# Cosets above conjugate quotient elements have identical histograms. Enumerate
# normal quotients and all induced permutations of classes from their isomorphisms.

SexticMakeQuotient := function(groupIndex, group, kernel)
    local hom, quotient, classes, reps, sizes, histFixed, histType, g, c,
          fixed, type, partitions, maps, indices, aut, generator, images;
    hom := NaturalHomomorphismByNormalSubgroup(group, kernel);
    quotient := Image(hom);
    classes := ConjugacyClasses(quotient);
    reps := List(classes, Representative);
    sizes := List(classes, Size);
    partitions := Partitions(6);
    histFixed := List(classes, cl -> List([0..6], j -> 0));
    histType := List(classes, cl -> List(partitions, j -> 0));
    for g in Elements(group) do
        c := PositionProperty(classes, cl -> Image(hom,g) in cl);
        fixed := 1 + Number([1..6], j -> j^g = j);
        type := Position(partitions,Reversed(SortedList(CycleLengths(g,[1..6]))));
        histFixed[c][fixed] := histFixed[c][fixed]+1;
        histType[c][type] := histType[c][type]+1;
    od;
    for c in [1..Length(classes)] do
        histFixed[c] := List(histFixed[c], x -> x / sizes[c]);
        histType[c] := List(histType[c], x -> x / sizes[c]);
        if not ForAll([histFixed[c],histType[c]], h ->
            Sum(h)=Size(kernel) and ForAll(h,IsInt)) then
            Error("Inconsistent single-fiber histogram");
        fi;
    od;
    maps := [()];
    if Size(quotient) > 1 then
        aut := AutomorphismGroup(quotient);
        for generator in GeneratorsOfGroup(aut) do
            images := List(reps, x -> Image(generator,x));
            indices := List(images, x -> PositionProperty(classes, cl -> x in cl));
            Add(maps, PermList(indices));
        od;
    fi;
    return rec(idx:=groupIndex, q:=quotient, k:=Size(kernel), classes:=classes,
               reps:=reps, sizes:=sizes, f:=histFixed, t:=histType,
               twists:=Elements(Group(maps)));
end;

SexticPareto := function(points)
    return Filtered(points, p -> not ForAny(points, q ->
        q<>p and q[1]<=p[1] and q[2]<=p[2]));
end;

SexticAudit := function()
    local data,i,j,g,kernel,a,b,iso,classes,twist,total,agreeF,agreeT,c,k,delta,
          tested,points,near,witnesses,front,faithful,sameClosure,groups,point;
    groups := NrTransitiveGroups(6);
    data := [];
    for i in [1..groups] do
        g := TransitiveGroup(6,i);
        for kernel in NormalSubgroups(g) do
            Add(data,SexticMakeQuotient(i,g,kernel));
        od;
    od;
    tested := 0;
    points := [];
    witnesses := [];
    faithful := [];
    for i in [1..Length(data)] do
        a := data[i];
        for j in [i..Length(data)] do
            b := data[j];
            if Size(a.q) <> Size(b.q) then continue; fi;
            iso := IsomorphismGroups(a.q,b.q);
            if iso=fail then continue; fi;
            # Each isomorphism equals iso followed by a target automorphism.
            classes := List(a.reps, x ->
                PositionProperty(b.classes, cl -> Image(iso,x) in cl));
            total := Size(a.q)*a.k*b.k;
            for twist in b.twists do
                agreeF := 0;
                agreeT := 0;
                for c in [1..Length(classes)] do
                    k := classes[c]^twist;
                    agreeF := agreeF+a.sizes[c]*(a.f[c]*b.f[k]);
                    agreeT := agreeT+a.sizes[c]*(a.t[c]*b.t[k]);
                od;
                tested := tested+1;
                delta := [total-agreeF,total-agreeT]/total;
                if delta[1]>delta[2] or (delta[1]=0 and delta[2]<>0) then
                    Error("Inconsistent mismatch statistics");
                fi;
                if delta[1]>0 then
                    AddSet(points,delta);
                    if a.k=1 and b.k=1 then AddSet(faithful,delta); fi;
                    if delta[1]<=1/8 then
                        AddSet(witnesses,[delta,a.idx,b.idx,a.k,b.k,Size(a.q),total]);
                    fi;
                fi;
            od;
        od;
    od;
    front := SexticPareto(points);
    sameClosure := SexticPareto(faithful);
    near := Filtered(points,p -> p[1]<1/8);
    if front<>[[1/9,2/9],[1/8,1/8]] or near<>[[1/9,2/9],[1/9,4/9]] then
        Error("Sextic Pareto verification failed");
    fi;
    Print("GAP ",GAPInfo.Version,"; TransGrp ",PackageInfo("transgrp")[1].Version,"\n");
    Print("Transitive groups: ",groups,"\n");
    Print("Group / normal subgroup choices: ",Length(data),"\n");
    Print("Compatible quotient isomorphisms after merging identical class maps: ",tested,"\n");
    Print("Distinct pairs with positive disagreement: ",Length(points),"\n");
    Print("Pareto frontier: ",front,"\n");
    Print("Pairs with fixed-point density below 1/8: ",near,"\n");
    Print("Least positive fixed-point mismatch: ",Minimum(List(points,p -> p[1])),"\n");
    Print("Least positive cycle-type mismatch: ",Minimum(List(points,p -> p[2])),"\n");
    Print("Pairs for identical normal closure, Pareto frontier: ",sameClosure,"\n");
    Print("Data for all witnesses at fixed-point density <= 1/8, duplicates merged\n");
    Print("[densities, left group index, right group index, kernel sizes, ",
          "common quotient order, joint order]\n");
    for point in witnesses do Print(point,"\n"); od;
    Print("All assertions passed.\n");
end;

SexticAudit();
QUIT;
