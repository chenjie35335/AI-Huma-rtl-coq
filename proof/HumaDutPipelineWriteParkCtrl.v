From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutReadZero.

From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcBankCheck.
From Huma Require Import HumaDutNpcDeepLdEval.
From Huma Require Import HumaDutNpcDeepLdWires.

From Huma Require Import HumaDutExLoadResponse HumaDutReadRoute.
Import ReadZero NpcBankCheck NpcDeepLdEval NpcDeepLdWires.
From Huma Require Import HumaNative HumaDutGuard HumaDutPipelineWriteParkPins HumaDutStore HumaDutPc.
Import NativeStore NpcDeepLdGate PipelineWriteParkPins.
Local Opaque NpcDeepLdGate.route NpcDeepLdWires.wires PipelineWriteParkPins.pin.

Module PipelineWriteParkCtrl.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma decode q:0<=q<64 -> flag st (id (wires q 27%nat))=true ->
 flag st (id (pin q 5%nat))=true /\ flag st (id (pin q 9%nat))=false.
Proof.
 intros Q V.
 pose proof (PipelineWriteParkPins.verified q Q) as D. unfold PipelineWriteParkPins.ok in D.
 set (p:=pin q) in *. set (w:=wires q) in *. set (g:=route q) in *.
 destruct (andb_prop _ _ D) as [D21 _].
 destruct (andb_prop _ _ D21) as [D20 _].
 destruct (andb_prop _ _ D20) as [D19 _].
 destruct (andb_prop _ _ D19) as [D18 _].
 destruct (andb_prop _ _ D18) as [D17 _].
 destruct (andb_prop _ _ D17) as [D16 _].
 destruct (andb_prop _ _ D16) as [D15 _].
 destruct (andb_prop _ _ D15) as [D14 _].
 destruct (andb_prop _ _ D14) as [D13 _].
 destruct (andb_prop _ _ D13) as [D12 _].
 destruct (andb_prop _ _ D12) as [D11 _].
 destruct (andb_prop _ _ D11) as [D10 P11].
 destruct (andb_prop _ _ D10) as [D9 P10].
 destruct (andb_prop _ _ D9) as [D8 P9].
 destruct (andb_prop _ _ D8) as [D7 P8].
 destruct (andb_prop _ _ D7) as [D6 P7].
 destruct (andb_prop _ _ D6) as [D5 P6].
 destruct (andb_prop _ _ D5) as [D4 P5].
 destruct (andb_prop _ _ D4) as [D3 P4].
 destruct (andb_prop _ _ D3) as [D2 P3].
 destruct (andb_prop _ _ D2) as [D1 _].
 destruct (andb_prop _ _ D1) as [P0 _].
 apply drive_ok in P3.
 apply drive_ok in P5.
 apply drive_ok in P6.
 apply drive_ok in P7.
 apply drive_ok in P8.
 apply drive_ok in P9.
 apply drive_ok in P10.
 apply drive_ok in P11.

 pose proof (NpcDeepLdWires.verified _ Q) as X. unfold NpcDeepLdWires.check in X.
 destruct (andb_prop _ _ X) as [X1 _]. destruct (andb_prop _ _ X1) as [_ X2].
 destruct (andb_prop _ _ X2) as [_ X3]. destruct (andb_prop _ _ X3) as [_ X4].
 destruct (andb_prop _ _ X4) as [_ X5]. destruct (andb_prop _ _ X5) as [_ X7]. destruct (andb_prop _ _ X7) as [_ X6].
 unfold wiretest in X6. apply drive_ok in X6.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ X6)) as A. fold w in A. rewrite V in A.
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ true 4 _ ltac:(lia) P3 A
   ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ P4))) as Y.
 pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ P3))) as Z. rewrite Y in Z.
 unfold rd in Z.
 assert (B5:PhysicalGuard.read d st (id (p 3%nat)) true).
 { apply (compute _ _ H _ _ _ _ _ _ P5). unfold eq3. unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Z. reflexivity. }
 assert (B6:PhysicalGuard.read d st (id (p 4%nat)) false).
 { apply (compute _ _ H _ _ _ _ _ _ P6).  unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Z. reflexivity. }
 assert (B8:PhysicalGuard.read d st (id (p 6%nat)) false).
 { apply (compute _ _ H _ _ _ _ _ _ P8). unfold eq3. unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Z. reflexivity. }
 assert (B9:PhysicalGuard.read d st (id (p 7%nat)) false).
 { apply (compute _ _ H _ _ _ _ _ _ P9). unfold eq3. unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Z. reflexivity. }
 assert (B10:PhysicalGuard.read d st (id (p 8%nat)) false).
 { apply (compute _ _ H _ _ _ _ _ _ P10). unfold eq3. unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Z. reflexivity. }
 split;apply ReadRoute.bit_value with (d:=d).
 - apply (compute _ _ H _ _ _ _ _ _ P7). unfold ev,join,op,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in B5,B6. rewrite B5,B6. reflexivity.
 - apply (compute _ _ H _ _ _ _ _ _ P11). unfold ev,join,op,node,RV.resize,RV.cast. cbn [evalExpr].
   unfold PhysicalGuard.read in B8,B9,B10. rewrite B8,B9,B10. reflexivity.
Qed.
End Logic.
End PipelineWriteParkCtrl.
