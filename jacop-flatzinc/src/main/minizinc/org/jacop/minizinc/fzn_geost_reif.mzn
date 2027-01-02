include "fzn_geost.mzn";

%-----------------------------------------------------------------------------%
% Reified geost: fzn_geost requires kind[o] in index_set(shape), which the
% standard predicate leaves out, so b <-> geost(1, [|1|], [|0|], [{1}, {1}],
% [|0|], [k]) with k in 1..3 had b = true for k = 3. The standard predicate
% also reads shape[s] for every value s of dom(kind[o]), and a value outside
% index_set(shape) made the reified and negated constraints disagree. Here b
% holds iff every kind is a shape and the objects do not overlap.
%-----------------------------------------------------------------------------%
predicate fzn_geost_reif(
                      int        : k           ,
    array[int,int] of int        : rect_size   ,
    array[int,int] of int        : rect_offset ,
    array[int    ] of set of int : shape       ,
    array[int,int] of var int    : x           ,
    array[int    ] of var int    : kind        ,
                      var bool   : b
) =
    b <-> (
        forall(o in index_set(kind))(kind[o] in index_set(shape))
        /\ jacop_geost_decomposition(k, rect_size, rect_offset, shape, x, kind)
    );
