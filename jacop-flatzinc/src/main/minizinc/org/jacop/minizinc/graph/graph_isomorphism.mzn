include "graph/fzn_graph_isomorphism.mzn";
include "graph/fzn_graph_isomorphism_decomposed.mzn";

predicate graph_isomorphism(array[int] of set of int: target, array[int] of set of int: pattern,
			    array[int] of int: target_type, array[int] of int: pattern_type,
			    array[int] of var int: map) =
assert(length(target) = length(target_type) /\ length(pattern) = length(pattern_type) /\ length(map) = length(pattern),
	      "graph_isomorphism: size of pattern and match as target/pattern and their types must be equal",
                if not (use_jacop_graph_constraints == false) then
                    fzn_graph_isomorphism(target, pattern, target_type, pattern_type, map)
                else
                    fzn_graph_isomorphism_decomposed(target, pattern, target_type, pattern_type, map)
                endif
           );
  
predicate graph_isomorphism(array[int] of set of int: target,
                            array[int] of set of int: pattern,
                            array[int] of var int: map) =
    graph_isomorphism(target, pattern,
                      array1d(index_set(target), [1 | i in index_set(target)]),
                      array1d(index_set(pattern), [1 | i in index_set(pattern)]), map);

% the target nodes are index_set(target_type) and the pattern nodes index_set(pattern_type), so a
% node without edges is a node too; an edge end must be a node
predicate graph_isomorphism(array[int,int ] of int: target, array[int,int] of int: pattern,
			    array[int] of int: target_type, array[int] of int: pattern_type,
			    array[int] of var int: map) =
     let {
        bool: no_t_edges = length(target) = 0,
        set of int: index_set_t_edges = if no_t_edges then {} else index_set_1of2(target) endif,
        set of int: t_nodes = index_set(target_type),
        int: t2_min = if no_t_edges then 1 else min(index_set_2of2(target)) endif,
        int: t2_max = if no_t_edges then 2 else max(index_set_2of2(target)) endif,
        array[t_nodes] of set of int: et = array1d(t_nodes, [ {target[j,t2_max] | j in index_set_t_edges where target[j,t2_min] = i} | i in t_nodes]),

        bool: no_p_edges = length(pattern) = 0,
        set of int: index_set_p_edges = if no_p_edges then {} else index_set_1of2(pattern) endif,
        set of int: p_nodes = index_set(pattern_type),
        int: p2_min = if no_p_edges then 1 else min(index_set_2of2(pattern)) endif,
        int: p2_max = if no_p_edges then 2 else max(index_set_2of2(pattern)) endif,
        array[p_nodes] of set of int: pt = array1d(p_nodes, [ {pattern[j,p2_max] | j in index_set_p_edges where pattern[j,p2_min] = i} | i in p_nodes])
     } in
     assert(forall (j in index_set_t_edges, k in t2_min..t2_max) (target[j,k] in t_nodes)
            /\ forall (j in index_set_p_edges, k in p2_min..p2_max) (pattern[j,k] in p_nodes),
            "graph_isomorphism: an edge has an end that is not a node",
            graph_isomorphism(et, pt, target_type, pattern_type, map));

% the nodes of target and pattern are index_set(map), as for the offset of fzn_graph_isomorphism
predicate graph_isomorphism(array[int,int ] of int: target, array[int,int] of int: pattern,
			    array[int] of var int: map) =
     let {
        bool: no_t_edges = length(target) = 0,
        set of int: index_set_t_edges = if no_t_edges then {} else index_set_1of2(target) endif,
        set of int: t_nodes = index_set(map),
        int: t2_min = if no_t_edges then 1 else min(index_set_2of2(target)) endif,
        int: t2_max = if no_t_edges then 2 else max(index_set_2of2(target)) endif,
        array[t_nodes] of set of int: et = array1d(t_nodes, [ {target[j,t2_max] | j in index_set_t_edges where target[j,t2_min] = i} | i in t_nodes]),

        bool: no_p_edges = length(pattern) = 0,
        set of int: index_set_p_edges = if no_p_edges then {} else index_set_1of2(pattern) endif,
        set of int: p_nodes = index_set(map),
        int: p2_min = if no_p_edges then 1 else min(index_set_2of2(pattern)) endif,
        int: p2_max = if no_p_edges then 2 else max(index_set_2of2(pattern)) endif,
        array[p_nodes] of set of int: pt = array1d(p_nodes, [ {pattern[j,p2_max] | j in index_set_p_edges where pattern[j,p2_min] = i} | i in p_nodes])
     } in
     assert(forall (j in index_set_t_edges, k in t2_min..t2_max) (target[j,k] in t_nodes)
            /\ forall (j in index_set_p_edges, k in p2_min..p2_max) (pattern[j,k] in p_nodes),
            "graph_isomorphism: an edge has an end that is not a node",
            graph_isomorphism(et, pt, map));
