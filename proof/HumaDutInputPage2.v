From Coq Require Import List.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutInputRange.
Lemma range_chunk2 : forallb (within_page internal_key) chunk2 = true.
Proof. vm_compute. reflexivity. Qed.
