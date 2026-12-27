From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
Module PipelineLoadSaved.
Import NpcDeepLdIqLsuBank LoadLogic.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires NpcDeepLdIqLsuDataPins
 NpcDeepLdIqLsuDataGate.
Definition mm q:=NpcDeepLdEligible.mm (NpcDeepLdEligible.route q).
Definition pins i:=let q:=Z.of_nat i in (id (mm q)=?id (wires q 38%nat)) &&
 (id (port q 7%nat)=?268370) && (id (regdata q)=?LdOwnerRead.ff q 12).
Lemma all:forallb pins (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque port wires regdata.
Lemma available q:0<=q<64 -> atwidth (mm q) 1.
Proof.
 intro Q. pose proof NpcDeepLdEligible.checked as X. cbv zeta in X. apply andb_prop in X as [_ T].
 pose proof (proj1 (forallb_forall _ _) T (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 unfold NpcDeepLdEligible.check in V. rewrite Z2Nat.id in V by lia. cbv zeta in V.
 rewrite !andb_true_iff in V. destruct V as [[[[ _ E] _] _] _].
 exact (width_of _ _ _ (drive_ok _ _ _ _ E)).
Qed.
Theorem source d st q:observed d st -> routed d st -> 0<=q<64 -> NpcDeepLdKeep.writing st q=true ->
 ExLoadBank.read st q=if PipelineLoadWordMux.device st q then word st 268370 else NpcDeepLdIqLsuResult.value st q.
Proof.
 intros H R Q B.
 pose proof (proj1 (forallb_forall _ _) all (Z.to_nat q) ltac:(apply in_seq;lia)) as T.
 unfold pins in T. rewrite Z2Nat.id in T by lia. cbv zeta in T.
 rewrite !andb_true_iff,!Z.eqb_eq in T. destruct T as [[A D] E].
 destruct (control _ _ _ H R Q (or_intror B)) as [X [Y Z]].
 pose proof (NpcDeepLdIqLsuDataPins.correct q Q) as C.
 unfold data in C. rewrite Z2Nat.id in C by lia. cbv zeta in C.
 rewrite !andb_true_iff in C.
 destruct C as [[[[[[[[A0 A1] A2] A3] A4] [[[A5 A6] A7] A8]] _] _] _].
 rewrite (aligned_slot st q Q).
 pose proof (andl _ _ H _ _ _ _ A4 A6 Y) as U.
 pose proof (andl _ _ H _ _ _ _ A1 A5 U) as V.
 rewrite (mux32 _ _ _ _ _ _ H (drive_ok _ _ _ _ A0) V (width_ok _ _ _ A2) (width_of _ _ _ (drive_ok _ _ _ _ A3))).
 pose proof (tap_bit _ _ H _ _ _ (available q Q)) as Bit.
 change (PhysicalGuard.read d st (id (mm q)) (flag st (id (mm q)))) in Bit. rewrite A in Bit.
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ (drive_ok _ _ _ _ A3) ltac:(lia) Bit
  (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ A7)) (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ A8))) as M.
 rewrite (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ A3)) (proj2 M)).
 unfold PipelineLoadWordMux.device,NpcDeepLdIqLsuResult.value. fold (mm q). rewrite A,D,E. reflexivity.
Qed.
End PipelineLoadSaved.
