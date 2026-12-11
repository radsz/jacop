predicate fzn_clique_decomposed(array[int,int] of int: a, array[int] of var bool: c) =
   let {
      set of int: index_set_edges = index_set_1of2(a),
      set of int: nodes = index_set(c),
      int: e_min = min(index_set_2of2(a)),
      int: e_max = max(index_set_2of2(a)),
      array[nodes] of set of int: e = array1d(nodes, [ {a[j,e_max] | j in index_set_edges where a[j,e_min] = i} union {a[j,e_min] | j in index_set_edges where a[j,e_max] = i} | i in nodes]),
   } in
   assert(e_max - e_min = 1,
          "wrong specification of the graph",
   assert(forall (j in index_set_edges, k in e_min..e_max) (a[j,k] in nodes),
          "clique: an edge has an end that is not a node of c",
          forall (i in nodes, j in nodes where i < j) (if not(j in e[i])
              then not(c[i] /\ c[j]) else true endif)
   ));
