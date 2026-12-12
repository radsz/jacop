predicate jacop_clique(array[int] of int: graph, array[int] of var bool: c, int: lb);

predicate fzn_clique(array[int,int] of int: graph, array[int] of var bool: c, int: lc) =
   let {
      bool: no_edges = length(graph) = 0,
      int: e_min = if no_edges then 1 else min(index_set_2of2(graph)) endif,
      int: e_max = if no_edges then 2 else max(index_set_2of2(graph)) endif,
   } in
   assert(e_max - e_min = 1,
          "wrong specification of the graph",
          jacop_clique(array1d(graph), c, lc)
    );
