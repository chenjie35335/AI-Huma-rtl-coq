From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutCapture HumaDutExLoadResponse HumaDutMatchDecodeBus.

From Huma Require Import HumaDutRobFlags HumaDutReclaim HumaDutStatusBits.

From Huma Require Import HumaDutPipelineRetryCause.

From Huma Require Import HumaDutPipelineFillSend.
Import PipelineFillSend.
From Huma Require Import HumaDutPipelineFillAckPins.
Import PipelineFillAckPins.
From Huma Require Import HumaDutPipelineFillAck HumaDutStqWrite.
Import PipelineFillAck.
From Huma Require Import HumaDutPipelineFillUp.
Import PipelineFillUp.
Module PipelineFillPending.
Definition occupied st:=flag st 268537.
Definition prior st:=Z.testbit (word st (id dis)) 1243.
Section View.
Variables d st:State.
Hypothesis H:observed d st.
Lemma cat a b w n x y:0<w -> 0<n<2^32 ->
 Select.good d st w a x -> Select.good d st n b y ->
 Select.good d st (w+n) (join (w+n) n a b) (parts x y w n).
Proof.
 intros W N [_ A] [_ B]. exact (conj (ArbBus.range _ _ _ _ W (proj1 N)) (join_value _ _ _ _ _ _ _ _ W N A B)).
Qed.
Lemma frame:exists x,Select.good d st 622 pkt x /\ Z.testbit x 621=true.
Proof.
 destruct wires as (_&_&L&D&_).
 assert (P1:Select.good d st 1 (RV.lit 1 1) 1) by (split;[lia|reflexivity]).
 assert (P2:Select.good d st 19 (RV.lit 19 2016) 2016) by (split;[lia|reflexivity]).
 assert (P3:Select.good d st 64 (RV.lit 64 (2^64-1)) (2^64-1)) by (split;[lia|reflexivity]).
 pose proof (cat (op line) _ 26 19 _ _ ltac:(lia) ltac:(lia) (PhysicalPc.get _ _ H _ _ _ _ L) P2) as A.
 pose proof (cat (op data) _ 512 64 _ _ ltac:(lia) ltac:(lia) (PhysicalPc.get _ _ H _ _ _ _ D) P3) as B.
 pose proof (cat _ _ 45 576 _ _ ltac:(lia) ltac:(lia) A B) as C.
 eexists. split;[exact (cat _ _ 1 621 _ _ ltac:(lia) ltac:(lia) P1 C)|].
 rewrite StatusBits.part_bit by lia. reflexivity.
Qed.
Lemma queued:Z.testbit (word st (id next)) 621=(usable st && prepared st || prior st).
Proof.
 destruct wires as (D&E&_&_&_&V&Y&G&_).
 destruct arbiter as (_&_&B&_&_&_&_&_&X).
 destruct registers as (_&_&A&_).
 pose proof (RobFlags.bit_at _ _ H _ X) as J. rewrite (pick_dc _ _ H) in J.
 pose proof (logical _ _ H _ _ _ _ _ A J (tap_bit _ _ H _ _ _ B)) as P.
 pose proof (logical _ _ H _ _ _ _ _ Y (PipelineRetryCause.invert _ _ H _ _ _ V (RobFlags.bit_at _ _ H _ D)) P) as R.
 assert (K:(pick st 1 (t dis 1244 1243)=?1)=prior st) by (exact (Reclaim.extract (word st (id dis)) 1243 ltac:(lia))).
 rewrite K in R.
 destruct frame as [x [Q T]].
 rewrite (ExLoadResponse.conditional _ _ H _ 622 _ _ _ _ _ _ ltac:(lia) G R Q (Bus.good_tap _ _ H 622 _ ltac:(lia) E)).
 assert (F:Z.testbit (pick st 622 (t dis 1244 622)) 621=prior st).
 { unfold prior. change (Z.testbit (StqWrite.cut (word st (id dis)) 622 622) 621=Z.testbit (word st (id dis)) 1243).
   unfold StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
   rewrite Z.mod_pow2_bits_low,<-Z.shiftr_div_pow2,Z.shiftr_spec by lia. reflexivity. }
 change (flag st (id ready)) with (prepared st).
 destruct (prior st), (usable st && prepared st);cbn [andb negb orb];assumption.
Qed.
End View.
Theorem step init env s j:DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 occupied (fst(s(S j)))=(ack (fst(s(S j))) || prior (fst(s j))).
Proof.
 intros L P. destruct wires as (_&_&_&_&B&_&_&X&Y&F).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [R U]].
 pose proof (Capture.capture _ _ _ R U _ _ _ F) as V.
 change (word (fst(s(S j))) 268537=pick (fst(s j)) 1 (t latch 1244 1243)) in V.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H K]].
 pose proof (cat _ _ (op next) (op low) 622 622 _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ X)) (PhysicalPc.get _ _ H _ _ _ _ B)) as A.
 pose proof (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H K Y ltac:(lia) A) as E. rewrite P in E.
 unfold occupied,flag. rewrite V.
 change ((bitSlice (word (fst(s j)) (id latch)) 1243 (1243+1)=?1)=(ack (fst(s(S j))) || prior (fst(s j)))).
 rewrite Reclaim.extract,E,StatusBits.part_bit by lia.
 change (Z.testbit (word (fst(s j)) (id next)) 621=(ack (fst(s(S j))) || prior (fst(s j)))).
 rewrite (queued _ _ H),(proj1 (accepted _ _ _ _ L P)). reflexivity.
Qed.
Corollary capture init env s j:DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 ack (fst(s(S j)))=true -> occupied (fst(s(S j)))=true.
Proof. intros L P A. now rewrite (step _ _ _ _ L P),A. Qed.
End PipelineFillPending.
