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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutGrant HumaDutSqNormal HumaDutSeqTotal HumaDutUpstream
  HumaDutChecker HumaDutPriority HumaDutLdStep HumaDutRobWrite HumaDutWalkTrace
  HumaDutFence HumaDutSafety.
From Huma Require Import HumaDutIrqFront HumaDutFetchValid HumaDutTransactions
  HumaDutWalkBank0 HumaDutWalkBank1 HumaDutWalkBank2 HumaDutReadTrace HumaDutTrapEffects.
From Huma Require Import HumaDutRetirement HumaDutModeStep HumaDutModePolicy HumaDutNoWrite HumaDutRedirectStep HumaDutDirectTrap HumaDutIrqPolicy.
From Huma Require Import HumaDutPc HumaDutModeRef HumaDutModeEvent HumaDutModeDut
  HumaDutIrqTarget HumaDutIrqVector HumaDutIrqExact HumaDutIrqSources HumaDutWbBase.
From Huma Require Import HumaDutCsrCause.
From Huma Require Import HumaDutCauseRef.
From Huma Require Import HumaDutCauseStep HumaDutIrqTval.
From Huma Require Import HumaDutIrqHold HumaDutIrqBits HumaDutIrqPack HumaDutIrqCapture HumaDutInput.
From Huma Require Import HumaDutIrqAllow HumaDutModeTrace HumaDutIrqWinner HumaDutIrqWindow HumaDutReclaim.
From Huma Require Import HumaDutStatusBits HumaCsrChecker.
Import StatusBits.
Local Open Scope Z_scope.
From Huma Require Import HumaDutStatusData.
Import StatusData.
From Huma Require Import HumaDutStatusGate.
From Huma Require Import HumaDutPipelineTrapBank HumaDutPipelineTrapFields HumaDutModeNextRef HumaDutModeNextTrap HumaDutStatusRef HumaDutStatusDut HumaDutCsrNormalStatus.
From Huma Require Import HumaDutPipelineTrapStatus HumaDutPipelineTrapEvent HumaDutPipelineTrapTarget HumaDutTrapNextAdmits
 HumaDutTrapNextEpc HumaDutTrapNextReplay HumaDutPipelineSeipPassive HumaDutCsrPathExact HumaDutModeNextCause
 HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement HumaDutWalkNextMode HumaDutFenceNextFetch
 HumaDutMatchRobPath HumaDutStqFastTypeQNoA HumaDutSequential HumaDutCsrNormalPins.
Import TrapLogic.
Module PipelineTrapValue.
Definition payload old:=bitSlice (word old 57950) 114 146.
Definition hardware old :=
 let x:=word old 89888 in
 if x =? 2 then 0 else if (x =? 64)||(x =? 2048) then word old 130106 else payload old.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B:=(PhysicalGuard.read d st).
Lemma combine k p n a b x y :
 row_at cells p n=Some (eqn k (VExprBinOp VBinBOr a b)) ->
 ev d st a=value 1 (Z.b2z x) -> ev d st b=value 1 (Z.b2z y) -> B k (x || y).
Proof.
 intros L X Y. apply (compute _ _ H _ _ _ _ _ _ L).
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite X,Y. destruct x,y;reflexivity.
Qed.
Lemma actual:CsrIrq.taken st=false -> CsrIrq.synchronous st=true -> TrapAgreement.mismatch st=false ->
 word st 57119=hardware st.
Proof.
 intros I T N.
 pose proof (RobFlags.bit_at d st H (event 6) ltac:(vm_compute;repeat constructor;discriminate)) as E6.
 pose proof (RobFlags.bit_at d st H (event 5) ltac:(vm_compute;repeat constructor;discriminate)) as E5.
 pose proof (RobFlags.bit_at d st H (event 4) ltac:(vm_compute;repeat constructor;discriminate)) as E4.
 pose proof (RobFlags.bit_at d st H (event 7) ltac:(vm_compute;repeat constructor;discriminate)) as E7.
 pose proof (RobFlags.bit_at d st H (event 11) ltac:(vm_compute;repeat constructor;discriminate)) as E11.
 pose proof (combine 57115 302 523 (tap_expr 1 (event 6)) (tap_expr 1 (event 5)) _ _ ltac:(vm_compute;reflexivity) E6 E5) as X.
 pose proof (combine 57116 306 230 (node 57115) (tap_expr 1 (event 4)) _ _ ltac:(vm_compute;reflexivity) X E4) as Y.
 pose proof (combine 57117 309 18 (node 57116) (tap_expr 1 (event 7)) _ _ ltac:(vm_compute;reflexivity) Y E7) as Z0.
 pose proof (combine 57118 315 311 (node 57117) (tap_expr 1 (event 11)) _ _ ltac:(vm_compute;reflexivity) Z0 E11) as V.
 assert (G:B 89899 (selected st 6 || selected st 11)).
 { apply (compute _ _ H 89899 1 302 525 (VExprBinOp VBinLOr (tap_expr 1 (event 6)) (tap_expr 1 (event 11))) _
     ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits]. rewrite E6,E11.
   unfold selected,bit_set. destruct (pick st 1 (event 6) =? 1),(pick st 1 (event 11) =? 1);reflexivity. }
 pose proof (LoadLogic.mux d st H 89900 306 253 32 89899 (node 130106) (tap_expr 32 (Tap 57950 147 (Some 114) 217 42))
   _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) G
   (PhysicalPc.get d st H 130106 32 267 631 ltac:(vm_compute;auto))
   (good_tap d st H 32 (Tap 57950 147 (Some 114) 217 42) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as A.
 pose proof (proj2 (LoadLogic.mux d st H 57119 322 709 32 57118 (node 89900) (RV.lit 32 0) _ _ 0
   ltac:(vm_compute;reflexivity) ltac:(lia) V A ltac:(split;[lia|reflexivity]))) as R.
 unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ R).
 unfold selected,bit_set,event,hardware,payload. cbn [pick key offset].
 destruct (ModeNextTrap.possible d st H I T N) as [J _].
 destruct J as [J|[J|[J|[J|[J|[J|[]]]]]]];rewrite <-J;reflexivity.
Qed.
Let c:=word st 224223.
Lemma check k n a:
 row_at cells 834 n=Some (eqn k (test (RV.lit 5 a) (node 224223))) ->
 0<=a<2^5 -> B k (a =? c).
Proof.
 intros L W. apply (compute _ _ H _ _ _ _ _ _ L).
 destruct (PhysicalPc.get d st H 224223 5 834 178 ltac:(vm_compute;auto)) as [C D].
 unfold test,ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in D. rewrite D.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((a mod 2^5) =? (c mod 2^5))))) = value 1 (Z.b2z (a =? c))).
 rewrite (Z.mod_small a _ W),(Z.mod_small c _ C). destruct (a =? c);reflexivity.
Qed.
Lemma zero:B 83894 (c =? 0).
Proof.
 apply (compute _ _ H 83894 1 834 549 (VExprUniOp VUniNot (node 224223)) _ ltac:(vm_compute;reflexivity)).
 destruct (PhysicalPc.get d st H 224223 5 834 178 ltac:(vm_compute;auto)) as [A R].
 unfold ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in R. rewrite R.
 fold c in A |- *. change (0<=c<32) in A.
 assert (K:c=Z.of_nat (Z.to_nat c)) by lia.
 assert (M:(Z.to_nat c<32)%nat) by lia.
 rewrite K. remember (Z.to_nat c) as i. do 32 (destruct i;[reflexivity|]). lia.
Qed.
Lemma pc : PhysicalGuard.active st -> flag st 208728=false -> good d st 32 (node 83502) (word st 104617).
Proof.
 intros [A _] I.
 pose proof (tap_bit _ _ H 209080 161 437 ltac:(vm_compute;auto)) as First.
 pose proof (tap_bit _ _ H 209087 162 367 ltac:(vm_compute;auto)) as Need.
  assert (Z1 : B 224624 false).
  { apply (compute _ _ H 224624 1 162 368
      (VExprBinOp VBinBAnd (node 209080) (RV.lit 1 0)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in First. rewrite First;destruct (flag st 209080);reflexivity. }
  assert (Z2 : B 224625 false).
  { apply (compute _ _ H 224625 1 167 91
      (VExprBinOp VBinBAnd (node 209087) (RV.lit 1 0)) _ ltac:(vm_compute;reflexivity)).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in Need. rewrite Need;destruct (flag st 209087);reflexivity. }
  pose proof (gate_or _ _ H 224626 190 105 224624 224625 _ _ ltac:(vm_compute;reflexivity) Z1 Z2) as No.
 pose proof (PhysicalPc.get d st H 104617 32 105 115 ltac:(vm_compute;auto)) as P.
 pose proof (LoadLogic.mux d st H 224627 191 83 32 224626 (node 224616) (node 104617) _ _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) No (PhysicalPc.get d st H 224616 32 115 30 ltac:(vm_compute;auto)) P) as Y.
 pose proof (LoadLogic.mux d st H 83499 193 305 32 104581 (node 224627) (node 104617) true _ _
   ltac:(vm_compute;reflexivity) ltac:(lia) (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) A) Y P) as X.
 pose proof (tap_bit _ _ H 208728 160 14 ltac:(vm_compute;auto)) as J. rewrite I in J.
 exact (LoadLogic.mux d st H 83502 196 23 32 208728 (node 104617) (node 83499) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) J P X).
Qed.
Definition illegal x:=if bitSlice x 0 2 =? 3 then x else bitSlice x 0 16.
Lemma illegal_value:good d st 32 (node 83475) (illegal (word st 209152)).
Proof.
 destruct (good_tap d st H 2 (Tap 209152 32 (Some 0) 197 62) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [B0 R].
 change (0<=bitSlice (word st 209152) 0 2 < 4) in B0.
 assert (F:B 83470 (bitSlice (word st 209152) 0 2 =? 3)).
 { apply (compute _ _ H 83470 1 198 101 (test (tap_expr 2 (Tap 209152 32 (Some 0) 197 62)) (RV.lit 2 3)) _
   ltac:(vm_compute;reflexivity)).
   unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in R. rewrite R.
   cbn [pick key offset]. change (0+2) with 2.
   set (x:=bitSlice (word st 209152) 0 2) in *.
   assert (K:x=0 \/ x=1 \/ x=2 \/ x=3) by lia. destruct K as [->|[->|[->| ->]]];reflexivity. }
 destruct (good_tap d st H 16 (Tap 209152 32 (Some 0) 197 62) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as [B1 X].
 pose proof (join_value d st 16 16 (RV.lit 16 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl X) as J.
 unfold parts in J. rewrite Z.shiftl_0_l,Z.lor_0_l,(Z.mod_small _ _ B1) in J.
 exact (LoadLogic.mux d st H 83475 217 136 32 83470 (node 209152)
   (join 32 16 (RV.lit 16 0) (tap_expr 16 (Tap 209152 32 (Some 0) 197 62))) _ _ (pick st 16 (Tap 209152 32 (Some 0) 197 62))
   ltac:(vm_compute;reflexivity) ltac:(lia) F (PhysicalPc.get d st H 209152 32 197 62 ltac:(vm_compute;auto))
   ltac:(split;[lia|exact J])).
Qed.
Definition value_at s k :=
 if k =? 0 then word s 83457 else if 2 =? k then
 (if flag s 66481 then illegal (word s 209152) else 0)
 else if (1 =? k)||(12 =? k) then word s 104617
 else if (5 =? k)||(4 =? k)||(13 =? k) then word s 100095
 else if (7 =? k)||(6 =? k)||(15 =? k) then word s 100104 else 0.
Lemma reference : PhysicalGuard.active st -> flag st 208728=false ->
 word st 83903=value_at st (ModeNextCause.exception st).
Proof.
 intros A I.
 pose proof (check 83747 540 7 ltac:(vm_compute;auto) ltac:(lia)) as X83747.
 pose proof (check 83750 541 6 ltac:(vm_compute;auto) ltac:(lia)) as X83750.
 pose proof (check 83766 542 15 ltac:(vm_compute;auto) ltac:(lia)) as X83766.
 pose proof (check 83793 543 5 ltac:(vm_compute;auto) ltac:(lia)) as X83793.
 pose proof (check 83798 544 4 ltac:(vm_compute;auto) ltac:(lia)) as X83798.
 pose proof (check 83812 545 13 ltac:(vm_compute;auto) ltac:(lia)) as X83812.
 pose proof (check 83839 546 1 ltac:(vm_compute;auto) ltac:(lia)) as X83839.
 pose proof (check 83848 547 12 ltac:(vm_compute;auto) ltac:(lia)) as X83848.
 pose proof (check 83876 548 2 ltac:(vm_compute;auto) ltac:(lia)) as X83876.
 pose proof (gate_or d st H 83757 835 246 83747 83750 _ _ ltac:(vm_compute;auto) X83747 X83750) as X83757.
 pose proof (gate_or d st H 83807 835 247 83793 83798 _ _ ltac:(vm_compute;auto) X83793 X83798) as X83807.
 pose proof (gate_or d st H 83853 835 248 83839 83848 _ _ ltac:(vm_compute;auto) X83839 X83848) as X83853.
 pose proof (gate_or d st H 83771 835 684 83757 83766 _ _ ltac:(vm_compute;auto) X83757 X83766) as X83771.
 pose proof (gate_or d st H 83821 835 685 83807 83812 _ _ ltac:(vm_compute;auto) X83807 X83812) as X83821.
 assert (Z0:good d st 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
 pose proof (LoadLogic.mux d st H 83780 836 202 32 83771 (node 100104) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;auto) ltac:(lia) X83771 (PhysicalPc.get d st H 100104 32 832 205 ltac:(vm_compute;auto)) Z0) as Y.
 pose proof (LoadLogic.mux d st H 83826 836 699 32 83821 (node 100095) (node 83780) _ _ _
    ltac:(vm_compute;auto) ltac:(lia) X83821 (PhysicalPc.get d st H 100095 32 832 204 ltac:(vm_compute;auto)) Y) as Z.
 pose proof (LoadLogic.mux d st H 83862 837 288 32 83853 (node 83502) (node 83826) _ _ _
    ltac:(vm_compute;auto) ltac:(lia) X83853 (pc A I) Z) as V.
 pose proof (LoadLogic.mux d st H 83488 835 680 32 66481 (node 83475) (RV.lit 32 0) _ _ _
    ltac:(vm_compute;auto) ltac:(lia) (tap_bit _ _ H 66481 835 245 ltac:(vm_compute;auto)) illegal_value Z0) as M.
 pose proof (LoadLogic.mux d st H 83881 837 661 32 83876 (node 83488) (node 83862) _ _ _
    ltac:(vm_compute;auto) ltac:(lia) X83876 M V) as G.
 pose proof (LoadLogic.mux d st H 83903 838 155 32 83894 (node 83457) (node 83881) _ _ _
    ltac:(vm_compute;auto) ltac:(lia) zero (PhysicalPc.get d st H 83457 32 831 153 ltac:(vm_compute;auto)) G) as Q.
 unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ (proj2 Q)), <- (ModeNextCause.reference d st H).
 reflexivity.
Qed.
End Circuit.
End PipelineTrapValue.
