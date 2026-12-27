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
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
Module PipelineLoadDevicePort.
Import ReadZero NpcDeepLdEval NpcBankCheck NpcDeepLdMask NpcDeepLdResponse NpcDeepLdEligible ExLoadQueue
 LoadLogic ExLoadMux.
Lemma active d st q:observed d st -> 0<=q<64 -> PipelineLoadWordMux.device st q=true ->
 NpcDeepLdKeep.state st q=8.
Proof.
 intros H Q Y. destruct (Z.eq_dec (NpcDeepLdKeep.state st q) 8) as [E|Y8];[exact E|].
 pose proof checked as X. cbv zeta in X. destruct (andb_prop _ _ X) as [X1 T].
 pose proof (proj1 (forallb_forall _ _) T (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 unfold check in V. rewrite Z2Nat.id in V by lia. cbv zeta in V.
 rewrite !andb_true_iff in V. destruct V as [[[[[[[[[A C] D] _] _] G] M] _] _] _].
 apply Z.eqb_eq in A.
 pose proof (status d st H (cur (route q)) (NpcDeepLdKeep.state st q) (width_ok _ _ _ C) ltac:(rewrite A;reflexivity)) as U.
 pose proof (off_value _ _ _ (andr _ _ H _ _ _ _ M D (unequal _ _ H _ _ _ 8 _ G Y8 ltac:(lia) U))) as O.
 unfold PipelineLoadWordMux.device in Y. congruence.
Qed.
Lemma writing init env s k n b:DutTrace.legal init env s k -> ExLoadLast.issued (fst(s k)) n b ->
 NpcDeepLdKeep.writing (fst(s k)) (ExLoadAgIssue.slot (fst(s k)) b)=true.
Proof.
 intros L A.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (ExLoadAgIssue.owner _ _ _ _ _ _ L A)) as Q.
 rewrite (NpcDeepLdWrite.actual _ _ H _ Q).
 destruct (PipelineLoadChannel.channel _ _ _ _ _ _ L A) as (c&e&M&W&_&E).
 destruct (NpcDeepLdIqLsuClean.connected _ _ M) as [[r [I [G0 T]]] _].
 pose proof (in_combine_r _ _ _ _ M) as J.
 pose proof (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) NpcDeepLdMask.check r I) e J) as X.
 unfold NpcDeepLdMask.linked in X. unfold LdOwnerRead.linked in T. rewrite T,Z.eqb_refl in X.
 apply existsb_exists in X as (u&L0&T0).
 unfold NpcDeepLdMask.compatible in T0. rewrite !andb_true_iff,!Z.eqb_eq in T0. destruct T0 as [[[AA BB] CC] DD].
 apply existsb_exists. exists u. split;[exact L0|].
 unfold matched,address in *. rewrite AA,BB,CC,DD,<-G0,W,E,Z.eqb_refl. reflexivity.
Qed.
End PipelineLoadDevicePort.
