From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadPort HumaStore.
From Huma Require Import HumaDutPipelineLoadExtract HumaDutPtwNextQuery HumaDutExLoadResponse HumaDutRobFlags.
From Huma Require Import HumaDutPipelineLoadExtend HumaDutPipelineWriteParkPins HumaDutNpcBankCheck HumaDutLoadHistory.
From Huma Require Import HumaDutPipelineLoadShifted.
From Huma Require Import HumaDutPipelineLoadExpandPins.
From Huma Require Import HumaDutPipelineLoadExpand HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutPipelineWriteIndex HumaDutPipelineLoadRawPins HumaDutStqPack.
From Huma Require Import HumaDutPipelineLoadCachePins HumaDutLdOwnerRead HumaDutExLoadAgUpdate.
From Huma Require Import HumaDutCapture HumaDutExMulCapture HumaDutPipelineLoadCache
 HumaDutNpcDeepLdIqLsuStage HumaDutNpcDeepLdIqLsuHasData HumaDutNpcDeepLdIqLsuPort HumaDutExLoadQueue
 HumaDutPipelineLoadEqual.
From Huma Require Import HumaDutPipelineLoadWordPins HumaDutPipelineLoadWordBank
 HumaDutResultCheck HumaDutPtwNextDrobStep.
From Huma Require Import HumaDutPipelineLoadRawClock.
Module PipelineLoadSample.
Import NpcBankCheck PipelineLoadRawClock ReadZero.
Lemma latch_ok m r:latch_b (ResultCheck.cache m) r=true ->
 row_at cells (ReadZero.page (saved r)) (ReadZero.idx (saved r)) =
 Some (RV.Eqn (id (saved r)) 32 true None (RV.resize 32 (op (latch r)))).
Proof.
 unfold latch_b. rewrite ResultCheck.cache_ok.
 destruct (row_at _ _ _) as [[j u [] [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X].
 now rewrite (ResultCheck.sound _ _ X).
Qed.
Definition retained st q:=word st (id (saved (row q))).
Definition taking st q:=flag st (id (enable (row q))).
Definition erased st q:=flag st (id (clear (row q))).
Lemma sampled d st q: observed d st -> routed d st -> 0<=q<64 ->
 word st (id (latch (row q)))=if erased st q then 0 else
 if taking st q then PipelineLoadWordBank.read st q else retained st q.
Proof.
 intros H R Q. pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 unfold test in V. rewrite Z2Nat.id in V by lia. cbv zeta in V.
 destruct (andb_prop _ _ V) as [V1 Z]. destruct (andb_prop _ _ V1) as [V2 E].
 destruct (andb_prop _ _ V2) as [V3 D]. destruct (andb_prop _ _ V3) as [V4 C].
 destruct (andb_prop _ _ V4) as [V5 I]. destruct (andb_prop _ _ V5) as [V6 B].
 destruct (andb_prop _ _ V6) as [V7 A]. destruct (andb_prop _ _ V7) as [K T].
 apply drive_ok in E,D,C. apply width_ok in K,T,A,B.
 pose proof (tap_bit _ _ H _ _ _ K) as G.
 assert (U:Select.good d st 32 (RV.lit 32 0) 0) by (split;[cbn;lia|reflexivity]).
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) E G U
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D))).
 unfold erased,taking,retained.
 destruct (flag st (id (clear (row q))));[reflexivity|].
 pose proof (PtwDrobStep.inactive _ _ H R _ _ _ _ _ _ _ _ 32 _ D ltac:(lia) (input_ok _ I) G
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ C))) as X.
 rewrite (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ D) (proj2 X)).
 rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) C
    (tap_bit _ _ H _ _ _ T) (PhysicalPc.get _ _ H _ _ _ _ A) (PhysicalPc.get _ _ H _ _ _ _ B)).
 rewrite (PipelineLoadWordPins.value _ _ Q). reflexivity.
Qed.
Lemma clock init env s p q:DutTrace.legal init env s (S p) -> 0<=q<64 ->
 let st:=fst(s p) in retained (fst(s(S p))) q=if erased st q then 0 else
 if taking st q then PipelineLoadWordBank.read st q else retained st q.
Proof.
 intros L Q st.
 destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
 refine (eq_trans _ (sampled _ _ q H R Q)). destruct (DutEdge.at_edge _ _ _ _ L) as [g [J A]].
 pose proof (proj1 (forallb_forall _ _) checked (Z.to_nat q) ltac:(apply in_seq;lia)) as V.
 unfold test in V. rewrite Z2Nat.id in V by lia. cbv zeta in V.
 destruct (andb_prop _ _ V) as [V1 Z]. destruct (andb_prop _ _ V1) as [_ E].
 pose proof (PhysicalPc.get _ _ J _ _ _ _ (width_of _ _ _ (drive_ok _ _ _ _ E))) as [W X].
 pose proof (Pack.resize_same g (fst(s p)) 32 (op(latch(row q))) _ ltac:(lia) W X) as Y.
 pose proof (A _ _ _ (latch_ok _ _ Z) eq_refl eq_refl _ Y) as T.
 unfold retained,word. cbn [RV.lhs] in T. rewrite T. reflexivity.
Qed.
End PipelineLoadSample.
