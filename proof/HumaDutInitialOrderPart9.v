From Coq Require Import Uint63.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInitialOrderCore.
Import OrderCore OrderSlice.
Lemma ordered_9 :
  stream registers cells_part576 boot = Some boot /\
  stream check cells_part576 (tree 75%uint63) = Some (tree 76%uint63).
Proof. apply comb_ok. vm_compute. reflexivity. Qed.
