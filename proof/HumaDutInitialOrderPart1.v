From Coq Require Import Uint63.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInitialOrderCore.
Import OrderCore OrderSlice.
Lemma ordered_1 :
  stream registers cells_part64 boot = Some boot /\
  stream check cells_part64 (tree 67%uint63) = Some (tree 68%uint63).
Proof. apply comb_ok. vm_compute. reflexivity. Qed.
