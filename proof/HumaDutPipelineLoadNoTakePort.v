From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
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
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.
From Huma Require Import HumaDutExLoadAgSelect HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdIqLsuValid.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutPipelineWritePriority HumaDutPipelineWriteEvidence HumaDutPipelineWriteMixed HumaDutPipelineWriteLaunch.

From Huma Require Import HumaDutPipelineLoadGroup HumaDutPipelineWriteWinner
 HumaDutPipelineOverlap HumaDutPipelineWriteRows HumaDutPipelineWriteMux
 HumaDutPipelineWriteIndex HumaDutNpcDeepLdIqLsuHasData HumaDutExMulCapture
 HumaDutPipelineLoadRawBypass HumaDutPipelineLoadFallback HumaDutPipelineLoadSample
 HumaDutNpcBankCheck HumaDutNpcDeepLdEval HumaDutResultCheck HumaDutExLoadMux.
From Huma Require Import HumaDutPipelineLoadWbd.
Module PipelineLoadNoTakePort.
Import PipelineLoadRawBypass NpcBankCheck PipelineLoadWbd NpcDeepLdIqLsuValid.
Section Run.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation f:=(ResultCheck.cache PipelineLoadRawBypass.mask).
Lemma disabled q i:0<=q<64 -> flag st (PipelineWriteRows.bank false q)=false ->
 (14<=i<18)%nat -> flag st (id (guard (arm (port_at q i))))=true -> flag st (id (allow (port_at q i)))=false.
Proof.
 intros Q F I G. pose proof (pins _ Q _ I) as V. unfold cert in V. rewrite !andb_true_iff in V.
 destruct (NpcDeepLdIqLsuValid.checked _ I) as [(_ & A & _ & _ & B & _) E].
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _
  (drive_ok _ _ _ _ (proj2 (proj1 V))) (tap_bit _ _ H _ _ _ A) (PipelineLoadWbd.compare _ _ _ H Q _ I))) in G.
 apply andb_true_iff in G as [_ X]. apply Z.eqb_eq in X. rewrite (PipelineWriteEvidence.location _ _ I) in X.
 pose proof (proj1 (NpcDeepLdIqLsuHasData.verify _ I)) as J.
 assert (P:atwidth (snd (NpcDeepLdIqLsuHasData.path i)) 1).
 { unfold NpcDeepLdIqLsuHasData.layout in J. destruct (NpcDeepLdIqLsuHasData.path i) as [[[x y] z] b].
   exact (width_of _ _ _ (proj2 (proj2 (proj2 J)))). }
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ (proj2 V))
   (tap_bit _ _ H _ _ _ (width_of _ _ _ B)) (tap_bit _ _ H _ _ _ P))),E.
 destruct (flag st (NpcDeepLdIqLsuHasData.selected i)) eqn:M;[|reflexivity].
 pose proof (PipelineWriteMux.selected d st i H I M) as M0. rewrite X,F in M0. discriminate.
Qed.
Lemma bypass b a x:base f b a x=true -> flag st (id (guard b))=false ->
 PipelineLoadFallback.off st a -> flag st (id (en b))=false.
Proof.
 unfold base. rewrite !andb_true_iff. intros [[[[[G _] W] _] E] _] F A.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ G)) as Z.
 assert (One:Select.good d st 1 (RV.lit 1 1) 1) by (split;[cbn;lia|reflexivity]).
 unfold flag. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) (drive_ok _ _ _ _ E) Z One
  (PipelineLoadFallback.prior _ _ H a W)), F. destruct a;[exact A|reflexivity].
Qed.
Lemma outer r a x:PipelineLoadRawBypass.layout cached f r a x=true ->
 (flag st (id (guard (arm r)))=true -> flag st (id (allow r))=false) ->
 PipelineLoadFallback.off st a -> flag st (id (en (arm r)))=false.
Proof.
 unfold PipelineLoadRawBypass.layout. cbv zeta. rewrite !andb_true_iff.
 intros [[[[[[[T G] _] V] J] _] E] _] F D.
 apply drive_ok in J,E.
 pose proof (tap_bit _ _ H _ _ _ (width_ok _ _ _ G)) as A.
 pose proof T as TC. unfold base in TC. rewrite !andb_true_iff in TC.
 destruct TC as [[[[[_ _] W] _] M] _]. apply drive_ok in M.
 unfold flag. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ _ ltac:(lia) E A
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ J)) (PipelineLoadFallback.prior _ _ H a W)).
 destruct (flag st (id (guard (arm r)))) eqn:Y.
 - rewrite (PipelineLoadFallback.pass _ _ H U _ 1 _ _ _ ltac:(lia) V J (width_of _ _ _ M) A).
   exact (bypass _ _ _ T (F eq_refl) D).
 - destruct a;[exact D|reflexivity].
Qed.
End Run.
End PipelineLoadNoTakePort.
