From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutSlots.

From Huma Require Import HumaDutPriority.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutCsrIrq.

From Huma Require Import HumaDutSequential.

From Huma Require Import HumaDutBankRead HumaDutCsrAlias HumaDutCsrSlots2 HumaDutCsrSlots3
 HumaDutCsrSlots4.

From Huma Require Import HumaDutNormalBank HumaDutCsrPathExact.
Module PipelinePassive.
Import NormalBank Sequential.
Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Hypothesis C:common old st i (fetch env s j i).

Definition fixed n:=(26<=n<=61 /\ n<>37 /\ n<>51)%nat.
Theorem bank n:fixed n -> PhysicalEvent.passes st n.
Proof.
 intros R. unfold fixed in R.
 assert (G:n=26%nat \/ n=27%nat \/ BankRead.checked n \/ n=33%nat \/ n=38%nat \/
       n=49%nat \/ n=50%nat \/ In n [39;40;41;45;47;48]%nat)
   by (unfold BankRead.checked;cbn;lia).
 destruct G as [->|[->|[B|[->|[->|[->|[->|X]]]]]]].
 - exact (PhysicalEvent.trace _ _ _ _ L (fun _=>CsrIrq.event _ _ _ _ L (proj1 (NormalBank.details _ _ _ C))) 26%nat ltac:(lia)).
 - exact (NormalBank.privilege _ _ _ _ L E C).
 - exact (NormalBank.bank _ _ _ _ L C n B).
 - exact (NormalBank.status _ _ _ _ L E C).
 - exact (proj2 (NormalBank.masks _ _ _ _ L E C)).
 - exact (proj1 (CsrAlias.aliases _ _ _ _ 33%nat 49%nat L (or_introl eq_refl)) (NormalBank.status _ _ _ _ L E C)).
 - exact (proj1 (CsrAlias.aliases _ _ _ _ 38%nat 50%nat L (or_intror (or_introl eq_refl))) (proj2 (NormalBank.masks _ _ _ _ L E C))).
 - destruct X as [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
   + exact (NormalBank.extra _ _ _ _ L E C 39%nat _ _ eq_refl eq_refl pin39 ltac:(lia)).
   + exact (NormalBank.extra _ _ _ _ L E C 40%nat _ _ eq_refl eq_refl pin40 ltac:(lia)).
   + exact (NormalBank.extra _ _ _ _ L E C 41%nat _ _ eq_refl eq_refl pin41 ltac:(lia)).
   + exact (NormalBank.extra _ _ _ _ L E C 45%nat _ _ eq_refl eq_refl pin45 ltac:(lia)).
   + exact (NormalBank.extra _ _ _ _ L E C 47%nat _ _ eq_refl eq_refl pin47 ltac:(lia)).
   + exact (NormalBank.extra _ _ _ _ L E C 48%nat _ _ eq_refl eq_refl pin48 ltac:(lia)).
Qed.

Theorem exact_bank n:(26<=n<=61)%nat ->
 (PhysicalEvent.passes st n <-> (n=37%nat \/ n=51%nat -> CsrPathExact.required env s j i)).
Proof.
 intro T. unfold st,i.
 destruct (Nat.eq_dec n 37) as [->|M].
 { rewrite (proj1 (CsrPathExact.masks _ _ _ _ L E C)). intuition. }
 destruct (Nat.eq_dec n 51) as [->|H].
 { rewrite (proj2 (CsrPathExact.masks _ _ _ _ L E C)). intuition. }
 split;[intros _ [B|B];contradiction|intro;apply bank;unfold fixed;lia].
Qed.
End Trace.
End PipelinePassive.
