From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutArbBus HumaDutStqWrite HumaDutMatchFtqLogic HumaDutMatchDiagTrace
  HumaDutPtwNextDirect.
Import ArbBus StqWrite.
From Huma Require Import HumaDutPtwNextRefill.
Import PtwRefill.
From Huma Require Import HumaDutPtwNextTranslated HumaDutWalkNextBarePhase HumaDutPtwNextPpn.
From Huma Require Import HumaDutPipelineVpnRefill.
From Huma Require Import HumaDutPtwNextHit.
Module PipelineVpnResponse.
Import PipelineVpnRefill.
Lemma ports : valid global /\ valid header /\ valid low49 /\ valid base /\ valid incoming /\ valid resolved.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Run.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma joined w n a b x y : 0<w -> 0<n<2^32 ->
  good d st w a x -> good d st n b y ->
  good d st (w+n) (join (w+n) n a b) (parts x y w n).
Proof.
  intros W N [_ X] [_ Y]. split;[apply ArbBus.range;lia|].
  exact (LoadLogic.join_value _ _ _ _ _ _ _ _ W N X Y).
Qed.
Lemma product : exists x,good d st 61 other (parts x (val st low49) 12 49).
Proof.
  destruct ports as (G & D & A & _).
  pose proof (joined 1 1 (RV.lit 1 1) (expr global) 1 _ ltac:(lia) ltac:(lia)
    ltac:(split;[lia|reflexivity]) (evaluate _ _ _ H G)) as B.
  pose proof (joined 2 10 _ (expr header) _ _ ltac:(lia) ltac:(lia) B (evaluate _ _ _ H D)) as C.
  eexists. exact (joined 12 49 _ (expr low49) _ _ ltac:(lia) ltac:(lia) C (evaluate _ _ _ H A)).
Qed.
Lemma eqpin: flag st 160024=true -> word st 271567=word st 158937.
Proof.
 pose proof (PtwHit.equal _ _ H 160024 115 401 20 (node 271567) (node 158937) _ _ ltac:(vm_compute;reflexivity) (PhysicalPc.get _ _ H 271567 20 874 315 ltac:(vm_compute;auto)) (PhysicalPc.get _ _ H 158937 20 110 171 ltac:(vm_compute;auto))) as B.
 rewrite (ReadRoute.bit_value _ _ _ _ B). apply Z.eqb_eq.
Qed.
Hypothesis T0:word st 262132=word st 271567.
Lemma first_value i : flag st 160024=true -> 29<=i<49 -> field_at st 330031 i=result st i.
Proof.
  intros B I. destruct product as [x A].
  pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H 330031 156 335 61 160041
    (expr base) other _ (val st base) _ ltac:(vm_compute;reflexivity) ltac:(lia)
    (tap_bit _ _ H 160041 122 282 ltac:(vm_compute;auto))
    (evaluate _ _ _ H (proj1 (proj2 (proj2 (proj2 ports))))) A)) as V.
  unfold field_at. rewrite V. destruct (flag st 160041);[apply base_bit|apply other_bit];auto. rewrite T0. exact (eqpin B).
Qed.
Local Notation B := (PhysicalGuard.read d st).
Local Notation M := (ev d st (tap_expr 1 pending)=value 1 1).
Lemma pass k w p n a t f j tp tn i :
  row_at cells p n = Some (assignment k w (VExprCond a (node t) (node f))) ->
  0<w -> input_at f 8 j -> located tp tn t w -> ev d st a=value 1 1 ->
  field_at st k i=field_at st t i.
Proof.
  intros T W I L A. destruct (PhysicalPc.get _ _ H _ _ _ _ L) as [Z0 D].
  pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ T W Z0 A D (U _ _ _ I)) as X.
  unfold field_at. rewrite (MatchFtqBus.same d st k w _ (conj Z0 X)). reflexivity.
Qed.
Lemma selected i : B 160023 false -> M -> B 159374 true -> B 160024 true ->
  29<=i<49 -> field_at st 330035 i=result st i.
Proof.
  intros V A F C I.
  rewrite (PtwRefill.pass _ _ H U 330035 162 395 160023 381705 330034 61 1109 161 499 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) V).
  rewrite (pass 330034 61 161 499 (tap_expr 1 pending) 330033 381704 1108 160 446 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (pass 330033 61 160 446 (node 159374) 330032 381703 1107 157 325 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) F).
  rewrite (pass 330032 61 157 325 (node 160024) 330031 381702 1106 156 335 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) C).
  exact (first_value _ ltac:(exact (ReadRoute.bit_value _ _ _ _ C)) I).
Qed.
Lemma packed_word i : B 160023 false -> M -> B 159374 true ->
  29<=i<49 -> field_at st 330048 i=result st i.
Proof.
  intros V A F I.
  rewrite (PtwRefill.pass _ _ H U 330048 193 389 160023 381714 330047 121 1118 191 110 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) V).
  rewrite (pass 330047 121 191 110 (tap_expr 1 pending) 330046 381713 1117 190 128 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) A).
  rewrite (pass 330046 121 190 128 (node 159374) 330045 381712 1116 168 2 i
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) F).
  destruct ports as (_ & _ & _ & _ & D & E).
  pose proof (tap_bit _ _ H 160024 115 401 ltac:(vm_compute;auto)) as C.
  rewrite (through _ _ H 330045 168 2 (node 160024) resolved incoming _ i
    ltac:(vm_compute;reflexivity) E D eq_refl ltac:(vm_compute;reflexivity) C).
  destruct (flag st 160024);[|exact (incoming_bit _ _ I)].
  cbn [val width resolved]. rewrite cut_split by lia. destruct (Z.ltb_spec i 61);[exact (selected _ V A F C I)|lia].
Qed.
End Run.
End PipelineVpnResponse.

