From Coq Require Import Uint63.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInitialOrderCore.
Import OrderCore OrderSlice.
Lemma ordered_11 :
  stream registers cells_part704 boot = Some boot /\
  stream check cells_part704 (tree 77%uint63) = Some (tree 78%uint63).
Proof. apply comb_ok. vm_compute. reflexivity. Qed.
