include "diffn_nonstrict.mzn";
include "fzn_diffn_k.mzn";

% Boxes with size 0 in some dimension are ignored.
predicate fzn_diffn_nonstrict_k(array[int,int] of var int: box_posn,
                            array[int,int] of var int: box_size) =
     let {
       set of int: DIMS = index_set_2of2(box_posn);
       set of int: BOXES = index_set_1of2(box_posn)
     } in
     % no box: holds, as in the standard decomposition (lb_array and the minimum of an empty
     % index set are undefined)
     if card(BOXES) = 0 then
       true
     elseif card(DIMS) = 2 then
       diffn_nonstrict([ box_posn[i,min(DIMS)] | i in BOXES ],
                       [ box_posn[i,max(DIMS)] | i in BOXES ],
                       [ box_size[i,min(DIMS)] | i in BOXES ],
                       [ box_size[i,max(DIMS)] | i in BOXES ] )
     elseif card(DIMS) = 0 then
       % no dimension: any two boxes overlap, as in the standard decomposition (exists over no
       % dimension); geost and DiffnK need a dimension, and lb_array of no size is an error
       card(BOXES) <= 1
     else if lb_array(box_size) >= 0 then
        jacop_diffn_k([ box_posn[i,j] | i in BOXES, j in DIMS ],
                      [ box_size[i,j] | i in BOXES, j in DIMS ], card(DIMS), false)
     else % a negative size: DiffnK assumes sizes >= 0
           forall(b1, b2 in BOXES where b1 < b2)
             (fzn_diffn_nonstrict_nonoverlap_k([ box_posn[b1,j] | j in DIMS ],
                                           [ box_size[b1,j] | j in DIMS ],
                                           [ box_posn[b2,j] | j in DIMS ],
                                           [ box_size[b2,j] | j in DIMS ] )
              )
     endif endif;

predicate fzn_diffn_nonstrict_nonoverlap_k(array[int] of var int: x1,
                                       array[int] of var int: w1,
                                       array[int] of var int: x2,
                                       array[int] of var int: w2) =
    exists(j in index_set(x1))
        (w1[j] = 0 \/ w2[j] = 0 \/ x1[j] + w1[j] <= x2[j] \/ x2[j] + w2[j] <= x1[j]);
