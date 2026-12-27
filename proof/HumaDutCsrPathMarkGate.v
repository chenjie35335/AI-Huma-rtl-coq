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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUpper HumaDutUChain.
Import Upper.
From Huma Require Import HumaDutUData HumaDutSeqDecode HumaDutStatusBits.
From Huma Require Import HumaDutNpcNextField.
Import NpcNextField.
From Huma Require Import HumaDutUMux.
From Huma Require Import HumaDutNpcNextIndirect HumaDutUValue.
From Huma Require Import HumaDutBankRef HumaDutCsrNormalImmediate HumaDutStqWrite HumaDutCsrWrite.
Import NpcNextIndirect.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathTable HumaDutCsrNormalSkip HumaDutIrqPack HumaDutIrqBits HumaDutTrapLogic.

From Huma Require Import HumaDutCsrPathAccess HumaDutCsrPathLookup HumaDutCsrPathField HumaDutCsrCommands HumaDutCsrNormalRequest HumaDutReadTree15.
From Huma Require Import HumaDutModeNextFault HumaDutCsrNormalStep HumaDutCsrPathPermit.
From Huma Require Import HumaDutResultRd HumaDutCsrPathRequest HumaDutRdDecode HumaDutRdLookup HumaDutRdPlan HumaDutNoWrite HumaDutGprAddr HumaDutCsrNormalImmediate HumaDutLoadHistory.
Module CsrPathMarkGate.
Import CsrPathAccess CsrPathPermit CsrCommands ReadRoute.
Definition selected st c :=
 if c=?4211 then flag st 96088 else if c=?20595 then negb (flag st 223394)
 else if c=?28787 then negb (flag st 223326) else flag st 98697.
Local Transparent LoadLogic.hit.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Let x:=word st 209152.
Lemma selected_code : CsrPathField.kind x -> flag st 224016=false ->
 selected st (LoadHistory.key x)=true.
Proof.
 intros K N.
 destruct (CsrPathPermit.gates _ _ H) as (_&_&G3&G4&G5&G6).
 pose proof (decode_eq _ _ H 209438 198 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia)) as B209438.
 pose proof (decode_eq _ _ H 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as B209427.
 pose proof (decode_eq _ _ H 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as B209426.
 pose proof (decode_eq _ _ H 209413 198 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia)) as B209413.
 pose proof (decode_eq _ _ H 209404 198 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia)) as B209404.
 pose proof (decode_eq _ _ H 209402 198 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia)) as B209402.
 pose proof (tap_bit _ _ H 223614 267 721 ltac:(vm_compute;auto)) as B223614.
 pose proof (tap_bit _ _ H 96088 819 719 ltac:(vm_compute;auto)) as B96088.
 pose proof (tap_bit _ _ H 98697 819 718 ltac:(vm_compute;auto)) as B98697.
 pose proof (tap_bit _ _ H 223394 819 568 ltac:(vm_compute;auto)) as B223394.
 pose proof (tap_bit _ _ H 223326 819 567 ltac:(vm_compute;auto)) as B223326.
 pose proof (tap_bit _ _ H 90726 431 456 ltac:(vm_compute;auto)) as B90726.
 pose proof (gate_or _ _ H 223627 819 720 223394 223614 _ _ ltac:(vm_compute;reflexivity) B223394 B223614) as B223627.
 pose proof (tap_bit _ _ H 223637 819 871 ltac:(vm_compute;auto)) as B223637.
 pose proof (logic_mux _ _ H 223648 820 47 96088 223637 223627 _ _ _ ltac:(vm_compute;reflexivity) B96088 B223637 B223627) as B223648.
 pose proof (logic_mux _ _ H 223662 820 198 209438 223648 223614 _ _ _ ltac:(vm_compute;reflexivity) B209438 B223648 B223614) as T223662.
 pose proof (ReadRoute.bit_value _ _ _ _ T223662) as U1.
 pose proof (tap_bit _ _ H 223662 820 198 ltac:(vm_compute;auto)) as B223662.
 pose proof (gate_or _ _ H 223671 820 351 223326 223662 _ _ ltac:(vm_compute;reflexivity) B223326 B223662) as B223671.
 pose proof (tap_bit _ _ H 223684 820 520 ltac:(vm_compute;auto)) as B223684.
 pose proof (logic_mux _ _ H 223697 820 755 90726 223684 223671 _ _ _ ltac:(vm_compute;reflexivity) B90726 B223684 B223671) as B223697.
 pose proof (logic_mux _ _ H 223711 821 63 98697 223697 223671 _ _ _ ltac:(vm_compute;reflexivity) B98697 B223697 B223671) as B223711.
 pose proof (logic_mux _ _ H 223725 821 148 209427 223711 223662 _ _ _ ltac:(vm_compute;reflexivity) B209427 B223711 B223662) as T223725.
 pose proof (ReadRoute.bit_value _ _ _ _ T223725) as U2.
 pose proof (tap_bit _ _ H 223725 821 148 ltac:(vm_compute;auto)) as B223725.
 pose proof (gate_or _ _ H 223739 821 231 223326 223725 _ _ ltac:(vm_compute;reflexivity) B223326 B223725) as B223739.
 pose proof (tap_bit _ _ H 223755 821 309 ltac:(vm_compute;auto)) as B223755.
 pose proof (logic_mux _ _ H 223770 821 387 90726 223755 223739 _ _ _ ltac:(vm_compute;reflexivity) B90726 B223755 B223739) as B223770.
 pose proof (logic_mux _ _ H 223787 821 498 98697 223770 223739 _ _ _ ltac:(vm_compute;reflexivity) B98697 B223770 B223739) as B223787.
 pose proof (logic_mux _ _ H 223805 821 608 209426 223787 223725 _ _ _ ltac:(vm_compute;reflexivity) B209426 B223787 B223725) as T223805.
 pose proof (ReadRoute.bit_value _ _ _ _ T223805) as U3.
 pose proof (tap_bit _ _ H 223805 821 608 ltac:(vm_compute;auto)) as B223805.
 pose proof (gate_or _ _ H 223821 821 718 223394 223805 _ _ ltac:(vm_compute;reflexivity) B223394 B223805) as B223821.
 pose proof (tap_bit _ _ H 223838 821 829 ltac:(vm_compute;auto)) as B223838.
 pose proof (logic_mux _ _ H 223850 821 939 223394 223821 223838 _ _ _ ltac:(vm_compute;reflexivity) B223394 B223821 B223838) as B223850.
 pose proof (logic_mux _ _ H 223863 822 37 209413 223850 223805 _ _ _ ltac:(vm_compute;reflexivity) B209413 B223850 B223805) as T223863.
 pose proof (ReadRoute.bit_value _ _ _ _ T223863) as U4.
 pose proof (tap_bit _ _ H 223863 822 37 ltac:(vm_compute;auto)) as B223863.
 pose proof (gate_or _ _ H 223879 822 409 223326 223863 _ _ ltac:(vm_compute;reflexivity) B223326 B223863) as B223879.
 pose proof (tap_bit _ _ H 223890 822 713 ltac:(vm_compute;auto)) as B223890.
 pose proof (logic_mux _ _ H 223904 822 889 90726 223890 223879 _ _ _ ltac:(vm_compute;reflexivity) B90726 B223890 B223879) as B223904.
 pose proof (logic_mux _ _ H 223919 823 22 98697 223904 223879 _ _ _ ltac:(vm_compute;reflexivity) B98697 B223904 B223879) as B223919.
 pose proof (logic_mux _ _ H 223932 823 198 209404 223919 223863 _ _ _ ltac:(vm_compute;reflexivity) B209404 B223919 B223863) as T223932.
 pose proof (ReadRoute.bit_value _ _ _ _ T223932) as U5.
 pose proof (tap_bit _ _ H 223932 823 198 ltac:(vm_compute;auto)) as B223932.
 pose proof (gate_or _ _ H 223948 823 374 223326 223932 _ _ ltac:(vm_compute;reflexivity) B223326 B223932) as B223948.
 pose proof (tap_bit _ _ H 223959 823 550 ltac:(vm_compute;auto)) as B223959.
 pose proof (logic_mux _ _ H 223982 823 726 90726 223959 223948 _ _ _ ltac:(vm_compute;reflexivity) B90726 B223959 B223948) as B223982.
 pose proof (logic_mux _ _ H 224000 823 902 223326 223948 223982 _ _ _ ltac:(vm_compute;reflexivity) B223326 B223948 B223982) as B224000.
 pose proof (logic_mux _ _ H 224016 824 15 209402 224000 223932 _ _ _ ltac:(vm_compute;reflexivity) B209402 B224000 B223932) as T224016.
 pose proof (ReadRoute.bit_value _ _ _ _ T224016) as U6.


 clear - U1 U2 U3 U4 U5 U6 G3 G4 G5 G6 N K.
 assert (J:flag st 96088=negb (flag st 223394)) by (rewrite G3,G4;reflexivity).
 assert (T:flag st 98697=negb (flag st 223326)) by (rewrite G5,G6;reflexivity).
 clear G3 G4 G5 G6.
 unfold LoadLogic.hit in U1,U2,U3,U4,U5,U6.
 rewrite LoadHistory.canonical in U1,U2,U3,U4,U5,U6. fold x in U1,U2,U3,U4,U5,U6.
 destruct K as [K|[K|[K|[K|[K|[K|[]]]]]]];rewrite <-K in U1,U2,U3,U4,U5,U6 |- *.
 all: cbn [selected Z.eqb Pos.eqb andb orb] in U1,U2,U3,U4,U5,U6 |- *.
 all: rewrite ?J,?T; apply negb_true_iff; match goal with |- ?u=false => destruct u eqn:Z;[|reflexivity] end.
 all: rewrite U6,?U5,?U4,?U3,?U2,?U1,?J,?T,?Z in N;discriminate.
Qed.
Lemma nonzero : word st 225341<>0 -> flag st 98359=true.
Proof.
 intro N. destruct (PhysicalPc.get d st H 225341 5 406 658 ltac:(vm_compute;auto)) as [U V].
 apply (ReadRoute.bit_value d st). apply (compute _ _ H 98359 1 413 39 (VExprUniOp VUniOr (node 225341)) _ ltac:(vm_compute;reflexivity)).
 unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold rd in V. rewrite V.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (word st 225341 mod 2^5=?0)))))=value 1 1).
 now rewrite (Z.mod_small _ _ U),(proj2 (Z.eqb_neq _ _) N).
Qed.
End Circuit.
End CsrPathMarkGate.
