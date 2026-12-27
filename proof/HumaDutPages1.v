From Coq Require Import List.
From HumaDut Require Import HumaCircuit.
From Huma Require Import HumaDutDecode.

Lemma pages_1_decode : forallb valid_page chunk1 = true.
Proof. vm_compute. reflexivity. Qed.
