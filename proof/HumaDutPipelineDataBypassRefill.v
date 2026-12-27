From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutResult HumaDutReclaim HumaDutReadRoute
 HumaDutTrace.

From Huma Require Import HumaDutStqWrite HumaDutPtwNextDWrite.

From Huma Require Import HumaDutNpcDeepStaTlbWrite HumaDutStq.

From Huma Require Import HumaDutNpcDeepStaTlbRows HumaDutNpcDeepStaTlbMemory HumaDutNpcDeepStaTlbSource HumaDutNpcDeepStaTlbResident HumaDutNpcDeepLoadTlbResident HumaDutSelect HumaDutStore HumaNative.
From Huma Require Import HumaDutPack HumaDutGuard HumaDutPipelineDataCompare HumaDutPipelineDataForm HumaDutWalkNextBarePhase HumaDutPtwNext HumaDutPc.
From Huma Require Import HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrobCheck.
From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
From Huma Require Import HumaDutPtwNextDChain HumaDutNpcDeepStaTlbPath HumaDutNpcDeepStaTlbChainPpn HumaDutNpcDeepStaTlbSource HumaDutPipelineDataPath.
From Huma Require Import HumaDutLoadCore HumaDutPc HumaDutReadRoute HumaDutPtwNextDirect HumaDutPtwNextHit HumaDutNpcDeepLoadTlbPort HumaDutMatchDiagTrace HumaDutStqWrite HumaDutResultCheck HumaDutPipelineDataRelay.
From Huma Require Import HumaDutPipelineDataTag.
From Huma Require Import HumaDutPipelineDataBit HumaDutNpcDeepStaTlbWrite HumaDutPtwNextDWrite HumaDutStq.
From Huma Require Import HumaDutPipelineDataMatch HumaDutPipelineDataHeight HumaDutPipelineDataChain HumaDutPtwNextDport HumaDutPtwNextDFlow HumaDutNpcDeepLoadTlbChannel.
From Huma Require Import HumaDutPipelineDataVerified HumaDutPipelineDataBypassConsumed.
From Huma Require Import HumaDutPipelineDataBypassPins.
From Huma Require Import HumaDutPipelineDataBypassChain.
Module PipelineDataBypassRefill.
Import Select HumaNative NpcBankCheck PipelineDataBypassPins PipelineDataBypassConsumed PipelineDataCompare PipelineDataMatch PtwDPaths.
Section Run.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Variable i:nat.
Hypothesis I:(i<7)%nat.
Lemma level_zero l : drives l 1 (wrap (RV.lit 32 0) (NativeStore.join 32 1 (RV.lit 31 0) (tap_expr 1 (depth i)))) ->
 proper 1 (depth i) -> word st 271553=0 -> flag st (id l)=true.
Proof.
 intros A B Z.
 assert (E:PhysicalGuard.read d st (id l) true).
 { apply (compute _ _ H _ _ _ _ _ _ A).
   pose proof (ctrl _ _ H _ B) as T. rewrite (PipelineDataBypassChain.level _ _ H U i I) in T.
   change (ev d st (tap_expr 1 (depth i))=NativeStore.value 1 (Z.b2z (Z.testbit (word st 271553) 0))) in T. rewrite Z in T.
   unfold ev,wrap,Select.sign,NativeStore.join,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in T. rewrite T. reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ E).
Qed.
Lemma equal l o : 0<=o<=10 -> proper 10 (left i o) -> drives l 1 (dif i o) ->
 sense st (place (active i) 0)=true -> flag st (id l)=false ->
 StqWrite.cut (word st 271558) o 10=StqWrite.cut (va st i) o 10.
Proof.
 intros O T D A B. destruct (rhs st i o I O) as [P Y].
 rewrite <- Y,<- (PipelineDataBypassChain.source _ _ H U i I o O A).
 exact (ne _ _ H _ _ _ _ _ _ _ D (good_tap _ _ H 10 _ ltac:(lia) T) (good_tap _ _ H 10 _ ltac:(lia) P) B).
Qed.
Lemma valid : flag st (id (refill i))=true ->
 StqWrite.cut (word st 271558) 10 10=StqWrite.cut (va st i) 10 10 /\
 (word st 271553=0 -> StqWrite.cut (word st 271558) 0 10=StqWrite.cut (va st i) 0 10).
Proof.
 intro V. destruct (checked i I) as (P&T&A1&A0&B&R&A&C&D&E&F&G).
 pose proof (ReadRoute.bit_value _ _ _ _ (PtwNext.land _ _ H _ _ _ _ _ _ _ R
  (ctrl _ _ H _ P) (tap_bit _ _ H _ _ _ (width_of _ _ _ A)))) as K.
 rewrite K in V. apply andb_prop in V as [S V].
 destruct (PipelineDataVerified.drop _ _ H _ _ _ A (width_of _ _ _ C) (width_of _ _ _ D) V) as [P1 P2].
 split;[exact (equal _ 10 ltac:(lia) A1 C S P1)|].
 intro Z. destruct (PipelineDataVerified.drop _ _ H _ _ _ D (width_of _ _ _ E) B P2) as [P3 _].
 pose proof (ReadRoute.bit_value _ _ _ _ (PtwNext.land _ _ H _ _ _ _ _ _ _ E
 (tap_bit _ _ H _ _ _ (width_of _ _ _ F)) (tap_bit _ _ H _ _ _ (width_of _ _ _ G)))) as M.
 rewrite M,(level_zero _ F T Z) in P3.
 exact (equal _ 0 ltac:(lia) A0 G S P3).
Qed.
End Run.
End PipelineDataBypassRefill.
