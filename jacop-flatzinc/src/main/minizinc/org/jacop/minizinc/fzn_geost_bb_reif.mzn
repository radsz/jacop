include "fzn_geost_reif.mzn";

%-----------------------------------------------------------------------------%
% Reified geost_bb: as fzn_geost_bb, every kind is a shape, the objects do not
% overlap and every rectangle of an object lies in the box l..u. The standard
% predicate leaves out the kinds outside index_set(shape) (see
% fzn_geost_reif.mzn).
%-----------------------------------------------------------------------------%
predicate fzn_geost_bb_reif(
                      int        : k           ,
    array[int,int] of int        : rect_size   ,
    array[int,int] of int        : rect_offset ,
    array[int    ] of set of int : shape       ,
    array[int,int] of var int    : x           ,
    array[int    ] of var int    : kind        ,
    array[int    ] of var int    : l           ,
    array[int    ] of var int    : u           ,
                      var bool   : b
) =
    b <-> (
        forall(o in index_set(kind))(kind[o] in index_set(shape))
        /\ jacop_geost_decomposition(k, rect_size, rect_offset, shape, x, kind)
        /\ forall(o in index_set(kind))(
            forall(s in dom(kind[o]) intersect index_set(shape))(
                kind[o] = s ->
                    forall(r in shape[s], j in 1..k)(
                        x[o,j] + rect_offset[r,j] >= l[j]
                    /\  x[o,j] + rect_offset[r,j] + rect_size[r,j] <= u[j]
                    )
            )
        )
    );
