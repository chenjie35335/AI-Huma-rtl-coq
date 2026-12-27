From Coq Require Import Uint63.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInitialOrderCore.
Import OrderCore OrderSlice.
Lemma ordered_0 :
  stream registers cells_part0 boot = Some boot /\
  stream check cells_part0 (tree 66%uint63) = Some (tree 67%uint63).
Proof. apply comb_ok. vm_compute. reflexivity. Qed.
