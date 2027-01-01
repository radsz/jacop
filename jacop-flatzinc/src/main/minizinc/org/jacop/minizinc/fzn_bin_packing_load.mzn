predicate jacop_bin_packing(array[int] of var int: bin, array[int] of var int: cap, array[int] of int: w, int: min_bin);

predicate fzn_bin_packing_load(array[int] of var int: load,
                           array[int] of var int: bin,
                           array[int] of int: w) =
         % the minimum of an empty index set is undefined; with no item every load is 0, as in the
         % standard decomposition
         if length(bin) = 0 then
           forall (b in index_set(load)) (load[b] = 0)
         else
           jacop_bin_packing(bin, load, w, min(index_set(load))) %% lb_array(bin))
         endif
    ;

%-----------------------------------------------------------------------------%
