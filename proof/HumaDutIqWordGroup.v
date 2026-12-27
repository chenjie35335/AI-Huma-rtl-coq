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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutWalkNextBareTrace HumaDutWalkNextBareGroup HumaDutMatchSource HumaDutMatchDiagField
 HumaDutWalkNextBarePhase HumaDutNpcDeepJalIqNop HumaDutMatchDiagLive HumaDutMatchFront
 HumaDutIqWordTrace HumaDutNpcDeepJalIqOrigin HumaDutWalkNextIqOrigin.
Module IqWordGroup.
From Huma Require Import HumaDutMatchDiagTrace.
Import MatchFront MatchDiagField MatchDiagTrace.
Definition lane l:=Tap (id (en (path l))) 1 None 483 (Z.to_nat (721+l)).
Lemma layout l:0<=l<8 ->
 ArbBus.field WalkGroup.group (130+32*l) 32=Some (Some (inst l)) /\
 ArbBus.field WalkGroup.group (386+l) 1=Some (Some (lane l)).
Proof.
 intro B. replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat l) as i.
 do 8 (destruct i;[vm_compute;split;reflexivity|]);lia.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma word_at l:0<=l<8 -> MatchSource.instruction (WalkGroup.source st) l=raw st l.
Proof.
 intro B. rewrite (WalkGroup.signal _ _ H).
 assert (W:width WalkGroup.group=447) by reflexivity.
 exact (slice _ _ _ (130+32*l) 32 _ H (proj1 WalkGroup.layout) ltac:(lia) ltac:(lia)
  ltac:(rewrite W;lia) (proj1 (layout _ B))).
Qed.
Lemma enable l:0<=l<8 -> word st (id (en (path l)))=1 ->
 MatchDiagLive.lane_bit (view (WalkGroup.source st) Valid) l=1.
Proof.
 intros B A.
 assert (W:width WalkGroup.group=447) by reflexivity.
 pose proof (slice _ _ _ (386+l) 1 _ H (proj1 WalkGroup.layout) ltac:(lia) ltac:(lia)
  ltac:(rewrite W;lia) (proj2 (layout _ B))) as X.
 rewrite <- (WalkGroup.signal _ _ H),<- (WalkPhase.nested _ 386 8 l 1) in X by lia.
 change (StqWrite.cut (StqWrite.cut (WalkGroup.source st) 386 8) l 1=word st (id (en (path l)))) in X.
 unfold StqWrite.cut at 1 in X. rewrite bitSlice_alt in X by lia. unfold bitSlice' in X.
 replace (l+1-l) with 1 in X by lia. rewrite <- Z.shiftr_div_pow2 in X by lia.
 exact (eq_trans X A).
Qed.
Lemma live l:0<=l<8 -> raw st l<>19 ->
 MatchDiagLive.lane_bit (view (WalkGroup.source st) Valid) l=1.
Proof.
 intros B V. apply (enable l B). apply Z.eqb_eq. exact (proj1 (NpcDeepJalIqNop.nop _ _ H _ B V)).
Qed.
End Run.
Theorem consistent init env s k t l : DutTrace.legal init env s k ->
 WalkIqOrigin.source s k=Some t -> 0<=l<8 ->
 MatchSource.instruction (word (cycle s k) 177195) l=StqWrite.cut (word (cycle s k) 160399) (32*l) 32.
Proof.
 intros L O B. rewrite (IqWordTrace.read _ _ _ _ _ _ L O B).
 pose proof (proj1 (WalkIqOrigin.decode _ _ _ _ _ L O)) as T.
 destruct (Frame.at_edge _ _ _ _ (WalkOrigin.prefix _ _ _ _ t L ltac:(lia))) as [d H].
 exact (eq_trans (word_at _ _ H _ B) (eq_sym (proj2 (proj2 (NpcDeepJalIqOrigin.linked _ _ _ _ _ _ L O B))))).
Qed.
End IqWordGroup.
