include "all_different.mzn";

% the target nodes are index_set(target_type) and the pattern nodes index_set(match), so a
% node without edges is a node too; an edge end must be a node
predicate fzn_sub_graph_match_decomposed(array[int,int] of int: target_graph, array[int,int] of int: pattern_graph,
                                         array[int] of int: target_type, array[int] of int: pattern_type,
                                         array[int] of var int: match) =
   let {
      bool: no_t_edges = length(target_graph) = 0,
      set of int: index_set_t_edges = if no_t_edges then {} else index_set_1of2(target_graph) endif,
      set of int: t_nodes = index_set(target_type),
      int: t2_min = if no_t_edges then 1 else min(index_set_2of2(target_graph)) endif,
      int: t2_max = if no_t_edges then 2 else max(index_set_2of2(target_graph)) endif,
      array[t_nodes] of set of int: et = array1d(t_nodes, [ {target_graph[j,t2_max] | j in index_set_t_edges where target_graph[j,t2_min] = i}
                                                 union {target_graph[j,t2_min] | j in index_set_t_edges where target_graph[j,t2_max] = i} | i in t_nodes]),

      bool: no_p_edges = length(pattern_graph) = 0,
      set of int: index_set_p_edges = if no_p_edges then {} else index_set_1of2(pattern_graph) endif,
      set of int: p_nodes = index_set(match),
      int: p2_min = if no_p_edges then 1 else min(index_set_2of2(pattern_graph)) endif,
      int: p2_max = if no_p_edges then 2 else max(index_set_2of2(pattern_graph)) endif,
      array[p_nodes] of set of int: pt = array1d(p_nodes, [ {pattern_graph[j,p2_max] | j in index_set_p_edges where pattern_graph[j,p2_min] = i}
                                                 union {pattern_graph[j,p2_min] | j in index_set_p_edges where pattern_graph[j,p2_max] = i} | i in p_nodes]),
   } in
   assert(forall (j in index_set_t_edges, k in t2_min..t2_max) (target_graph[j,k] in t_nodes)
          /\ forall (j in index_set_p_edges, k in p2_min..p2_max) (pattern_graph[j,k] in p_nodes),
          "sub_graph_match: an edge has an end that is not a node",
      all_different(match) :: domain
      /\
      forall (i in index_set(match)) (pattern_type[i] = target_type[match[i]])
      /\
      % forall (i in index_set(match), j in pt[i]) (match[j] in et[match[i]])  %% monomorphism condition
      % /\
      forall (i,j in index_set(match) where i != j) (match[j] in et[match[i]] <-> j in pt[i])  %% isomorphism constraint
   );
