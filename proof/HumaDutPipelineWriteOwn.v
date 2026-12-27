From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.

From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutPipelineWritePort HumaDutNpcDeepLdIqLsuStage
 HumaDutNpcDeepLdIqLsuValid.
Import NpcDeepLdIqLsuStage NpcDeepLdIqLsuValid PipelineWritePort.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
Module PipelineWriteOwn.
Definition owner:=L 177400 809 222.
Definition tag:=L 271578 874 326.
Definition prefix:=join 32 4 (RV.lit 28 134217728) (op tag).
Lemma forced z:0<=z<16 -> bitSlice (parts 134217728 z 28 4) 31 32=1.
Proof.
 intro Z. assert (T:z=0 \/ z=1 \/ z=2 \/ z=3 \/ z=4 \/ z=5 \/ z=6 \/ z=7 \/ z=8 \/ z=9 \/ z=10 \/ z=11 \/ z=12 \/ z=13 \/ z=14 \/ z=15) by lia.
 repeat destruct T as [->|T];try reflexivity. rewrite T;reflexivity.
Qed.
Definition target d st i := exists a b,
 ev d st (prod i)=value 1 (Z.b2z a) /\ Select.good d st 32 (source i) b /\
 (a=true -> forall q,packet b q -> flag st (id (send (row i)))=true /\ flag st (id (enabled (line i)))=true /\ pick st 6 (entry (line1 i))=q).
Lemma ordinary d st i: observed d st -> (14<=i<18)%nat ->
 flag st (id (send (row i)))=true -> forall q,packet (ArbBus.val st (pla i)) q ->
 flag st (id (send (row i)))=true /\ flag st (id (enabled (line i)))=true /\ pick st 6 (entry (line1 i))=q.
Proof.
 intros H I F q [_ Q].
 destruct (checked _ I) as (_&_&_&_&_&_&_&_&_&R&A&B&V).
 split;[exact F|]. split;[exact (proj1 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ R A B F))|].
 pose proof (ArbBus.slice _ _ (pla i) 0 6 (Some (entry (line1 i))) H V
   ltac:(lia) ltac:(lia) ltac:(change (6<=32);lia) ltac:(reflexivity)) as E.
 rewrite <-Q. exact (eq_sym E).
Qed.
Lemma supply d st i:observed d st -> (14<=i<18)%nat -> target d st i.
Proof.
 intros H I. destruct (checked _ I) as (_&_&_&_&_&_&_&_&_&R&A&B&V).
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ R)) as E.
 pose proof (ArbBus.evaluate _ _ _ H V) as W. unfold target,prod,source.
 destruct (Nat.eqb i 17) eqn:F.
 2: { eexists; eexists. exact (conj E (conj W (ordinary _ _ _ H I))). }
 apply Nat.eqb_eq in F. subst i.
 assert (T:atwidth owner 1 /\ atwidth tag 4 /\
   drives (L 177403 809 565) 1 (VExprCond (op owner) (RV.lit 1 1) (op (send (row 17)))) /\
   drives (L 177405 809 566) 32 (VExprCond (op owner) prefix (ArbBus.expr (pla 17))))
 by (vm_compute;repeat constructor;discriminate).
 destruct T as (C&D&G&K).
 pose proof (tap_bit _ _ H _ _ _ C) as Y.
 destruct (PhysicalPc.get _ _ H _ _ _ _ D) as [J Z].
 assert (P: Select.good d st 32 prefix (parts 134217728 (word st (id tag)) 28 4)).
 { split;[exact (ArbBus.range _ _ 28 4 ltac:(lia) ltac:(lia))|].
   exact (join_value d st 28 4 (RV.lit 28 134217728) (op tag) 134217728 (word st (id tag)) ltac:(lia) ltac:(lia) eq_refl Z). }
 pose proof (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) K Y P W) as X.
 destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ K)) as [D1 D2].
 rewrite X in D1,D2.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) G Y ltac:(split;[lia|reflexivity])
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ R))) as L.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ G)) as M.
 unfold flag in M. rewrite L in M.
 destruct (flag st (id owner)).
 - exists true, (parts 134217728 (word st (id tag)) 28 4).
   split;[exact M|]. split;[exact (conj D1 D2)|]. intros _ q [C1 _]. rewrite (forced _ J) in C1. discriminate.
 - exists (flag st (id (send (row 17)))),(ArbBus.val st (pla 17)).
   split;[exact M|]. split;[exact (conj D1 D2)|]. apply ordinary with d;assumption.
Qed.
End PipelineWriteOwn.
