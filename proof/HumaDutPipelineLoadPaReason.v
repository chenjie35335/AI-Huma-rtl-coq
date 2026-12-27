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


From Huma Require Import HumaDutBus HumaDutResultCheck HumaDutTrace HumaDutPipelineLoadPaReasonPins HumaDutPipelineLoadPaEarly HumaDutPipelineOverlap HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep HumaDutCapture HumaDutSelect HumaDutReadRoute.
Module PipelineLoadPaReason.
Import Bus PipelineLoadPaReasonPins PipelineLoadPaEarly PipelineOverlap.
Local Opaque loc lane.
Definition cause st q:=pick st 3 (t (lane q 17%nat) 15 9).
Definition missing st q:=select st q=true -> code st (lane q 17%nat)=2 /\ cause st q=0.
Definition saved st q:=word st (id (loc q 1%nat)).
Lemma ff q:0<=q<64 -> let l:=loc q in
 Capture.ff 3 (Tap (id (l 1%nat)) 3 None (ReadZero.page (l 1%nat)) (idx (l 1%nat))) (t (l 2%nat) 14 11).
Proof.
 intros Q l. pose proof (PipelineLoadPaReasonPins.verified _ Q) as D.
 unfold PipelineLoadPaReasonPins.ok in D. cbv zeta in D. fold l in D. rewrite !andb_true_iff in D.
 destruct D as (((((((((((A&B)&C)&E)&_)&_)&_)&_)&_)&_)&_)&_).
 split;[reflexivity|]. split;[lia|]. split.
 - split;[exact (width_of _ _ _ (drive_ok _ _ _ _ E))|]. vm_compute;repeat constructor;discriminate.
 - unfold NpcDeepLdState.latch_b in C. rewrite ResultCheck.cache_ok in C.
   change (row_at cells (ReadZero.page (l 1%nat)) (idx (l 1%nat))=Some (RV.Eqn (id (l 1%nat)) 3 true None
     (RV.resize 3 (tap_expr 3 (t (l 2%nat) 14 11))))).
   destruct (row_at _ _ _) as [[k w [] [u|] e]|];try discriminate.
   rewrite !andb_true_iff,!Z.eqb_eq in C. destruct C as [[-> ->] A0]. rewrite (ResultCheck.sound _ _ A0). reflexivity.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma decode q:0<=q<64 -> flag st (id (wires q 27%nat))=false ->
 missing st q -> after st q=4 -> (NpcDeepLdKeep.state st q=4 -> saved st q=0) ->
 word st (id (pin q 1%nat))=0 /\ flag st (id (pin q 5%nat))=true /\ flag st (id (pin q 9%nat))=false.
Proof.
 intros Q V M T Saved.
 pose proof (PipelineWriteParkPins.verified q Q) as D. unfold PipelineWriteParkPins.ok in D.
 set (p:=pin q) in *. set (w:=wires q) in *. set (g:=NpcDeepLdGate.route q) in *.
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

 clear D D1 D2. pose proof (PipelineLoadPaReasonPins.verified _ Q) as D.
 unfold PipelineLoadPaReasonPins.ok in D. cbv zeta in D. set (l:=loc q) in *. set (a:=lane q) in *. fold p in D.
 rewrite !andb_true_iff in D. destruct D as [[[[[[[[[[[D0 D1] _] _] _] _] _] _] _] _] _] _].
 apply drive_ok in D0,D1.
 assert (O:verify (ResultCheck.cache PipelineOverlap.mask) a=true).
 { pose proof PipelineOverlap.checked as C. cbv zeta in C. rewrite forallb_forall in C.
   specialize (C (Z.to_nat q) ltac:(apply in_seq;lia)). now rewrite Z2Nat.id in C by lia. }
 unfold verify in O. rewrite !andb_true_iff in O.
 destruct O as [[[[[[[[[[[[[[[[[[[[[[O1 _] _] _] O2] _] _] _] _] _] _] _] _] O3] _] _] _] _] _] _] _] _] _].
 pose proof (width_ok _ _ _ O2) as W2.
 pose proof (logical _ _ H _ _ _ _ _ D0 (tap_bit _ _ H _ _ _ (width_ok _ _ _ O1))
   (flag3 _ _ H _ _ 2 W2 ltac:(lia) O3)) as G.
 pose proof (proj2 (proj2 (proj2 (ff q Q)))) as Cf.
 cbn [Bus.key ReadZero.page Bus.page Bus.index] in Cf. assert (Fw:atwidth (l 1%nat) 3) by (unfold atwidth,located;fold l in Cf;rewrite Cf;split;reflexivity).
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ _ _ _ ltac:(lia) D1 G
   (good_tap _ _ H 3 (t (a 17%nat) 15 9) ltac:(lia) ltac:(split;[exact W2|cbn [offset size t];lia])) (PhysicalPc.get _ _ H _ _ _ _ Fw)) as Y0.
 change (word st (id (p 2%nat))=(if select st q && (code st (lane q 17%nat)=?2) then cause st q else saved st q)) in Y0.
 pose proof (ExLoadResponse.conditional _ _ H _ 3 _ _ _ false 4 _ ltac:(lia) P3 A
   ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_ok _ _ _ P4))) as Y.
 assert (Y1:word st (id (p 1%nat))=0).
 { rewrite Y. cbn beta iota. rewrite Y0. unfold after in T.
   destruct (select st q) eqn:S;[destruct (M S) as [G0 G1];rewrite G0;exact G1|exact (Saved T)]. }
 split;[exact Y1|].
 pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ P3))) as Z. rewrite Y1 in Z.
 unfold rd in Z.
 assert (B5:PhysicalGuard.read d st (id (p 3%nat)) false).
 { apply (compute _ _ H _ _ _ _ _ _ P5). unfold eq3. unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Z. reflexivity. }
 assert (B6:PhysicalGuard.read d st (id (p 4%nat)) true).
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
End PipelineLoadPaReason.

