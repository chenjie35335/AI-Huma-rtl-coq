From Coq Require Import Uint63.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInitialOrderCore.
Import OrderCore OrderSlice.
Lemma ordered_5 :
  stream registers cells_part320 boot = Some boot /\
  stream check cells_part320 (tree 71%uint63) = Some (tree 72%uint63).
Proof. apply comb_ok. vm_compute. reflexivity. Qed.
