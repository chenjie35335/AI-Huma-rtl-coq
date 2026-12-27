From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExMulWinner HumaDutCapture HumaDutStqWrite.

From Huma Require Import HumaDutPipelineWakeDivPick HumaDutPc.
From Huma Require Import HumaDutPipelineWakeDivPins.
Module PipelineWakeDivData.
Import PipelineWakeDivPick PipelineWakeDivPins.
Lemma clk d st a after w l src ff rst :
 observed d st -> observed a st -> DutEdge.updates a st after -> PhysicalGuard.read d st 2 rst ->
 0<w -> atwidth src w -> latch w l src ff ->
 word after (id l)=if rst then word st (id src) else 0.
Proof.
 intros H J U R W B [P Q].
 pose proof (Capture.capture _ _ _ J U _ _ _ Q) as C.
 change (word after (id l)=word st (id ff)) in C. rewrite C.
 destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [T D].
 pose proof (LoadLogic.mux _ _ H _ _ _ w _ _ _ _ _ 0 P W R (conj T D)
   ltac:(split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity])) as G.
 exact (ExMulWinner.read_word _ _ H _ _ _ (width_of _ _ _ P) G).
Qed.
Lemma pick_field d st b l w i src :
 observed d st -> 0<w -> 0<=i -> i+w<=43 -> atwidth src w -> select b l w i src ->
 word st (id l)=if flag st (id (any_ b)) then StqWrite.cut (word st (id (mux b))) i w else word st (id src).
Proof.
 intros H W I A B M.
 destruct (fields b) as [V [T _]].
 assert (P:proper w (ReadZero.t (mux b) 43 i)) by (split;[exact T|change (0<=i /\ i+w<=43 /\ 43<2^32);lia]).
 exact (ExMulWinner.read_word _ _ H _ _ _ (width_of _ _ _ M)
   (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ M W (tap_bit _ _ H _ _ _ V)
   (good_tap _ _ H w _ W P) (PhysicalPc.get _ _ H _ _ _ _ B))).
Qed.
Lemma decrement d st b :
 observed d st -> word st (id (count b))<>0 ->
 word st (id (decr b))=word st (id (count b))-1.
Proof.
 intros H X. destruct (fields b) as (_&_&C&_&_&_&_&_&_&_&_&_&_&D&_).
 destruct (PhysicalPc.get _ _ H _ _ _ _ C) as [B Y].
 apply (ExMulWinner.read_word _ _ H _ _ _ (width_of _ _ _ D)).
 split;[lia|]. apply (Frame.compute _ _ H _ _ _ _ _ _ D).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in Y. rewrite Y.
 set (n:=word st (id (count b))) in *. change (0<=n<16) in B.
 assert (Q:exists m,n=Z.of_nat m /\ (m<16)%nat) by (exists (Z.to_nat n);lia).
 destruct Q as [m [-> V]]. destruct m;[lia|]. do 15 (destruct m;[reflexivity|]);lia.
Qed.
End PipelineWakeDivData.
