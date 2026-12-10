predicate jacop_bin_packing_capacity(array[int] of var int: bin, array[int] of int: cap, array[int] of int: w, int: min_bin);

predicate fzn_bin_packing_capa(array[int] of int: c,
                           array[int] of var int: bin,
                           array[int] of int: w) =
       % the minimum of an empty index set is undefined; no item holds, as in the standard
       % decomposition (capacities are non-negative)
       if length(bin) = 0 then
         true
       else
         jacop_bin_packing_capacity(bin, c, w, min(index_set(c)))
       endif
    ;
