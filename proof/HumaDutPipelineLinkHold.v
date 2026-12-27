From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero HumaDutEdge.
Import Bus ReadZero.

From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchPipe HumaDutMatchExtract HumaDutStqWrite.

From Huma Require Import HumaDutMatchPipeEdge.

From Huma Require Import HumaDutPipelineField HumaDutPipelineLinkRead HumaDutPipelineLinkLiteral
 HumaDutMatchLatch HumaDutPclenRead HumaDutStq.
Module PipelineLinkHold.
Import MatchExtract MatchPipe MatchDecodeBus.
Definition src m:=id (snd (PipelineLinkRead.pair m)).
Definition dst m:=id (PipelineLinkLiteral.compact m).
Definition width st m:=cut (word st (in_key m)) 0 1.
Definition payload st m:=MatchLatch.packet (word st (in_key m)).
Lemma wiring m : (m<8)%nat ->
 seek (fresh (rename_stage m)) 0 1=Some (src m,0) /\
 seek (stale (rename_stage m)) 0 1=Some (dst m,0) /\
 MatchPipeEdge.r_ff 1 (dst m) m 0.
Proof. intro I. do 8 (destruct m;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma step init env s t m :
 DutTrace.legal init env s t -> (m<8)%nat -> powered (env t)=true ->
 width (fst(s t)) m =
 if take_rename (fst(s t)) then slice (fst(s t)) (single (src m)) 1 else slice (fst(s t)) (single (dst m)) 1.
Proof.
 intros L I P. destruct (wiring _ I) as [A [B _]].
 unfold width. rewrite (PipelineField.rename _ _ _ _ _ 0 1 _ _ L I ltac:(lia) ltac:(lia) ltac:(lia) A B),P. reflexivity.
Qed.
Lemma hold init env s t b m :
 DutTrace.legal init env s t -> (m<8)%nat -> (b<=t)%nat ->
 (forall p,(b<p<=t)%nat -> powered (env p)=true /\ take_rename (fst(s p))=false) ->
 width (fst(s t)) m=width (fst(s b)) m /\ payload (fst(s t)) m=payload (fst(s b)) m.
Proof.
 intros L I B. induction B as [|t B IH];intros H;[auto|].
 destruct (H (S t) ltac:(lia)) as [P T].
 destruct (IH (DutEdge.previous _ _ _ _ L) ltac:(intros;apply H;lia)) as [F G].
 split.
 - rewrite (step _ _ _ _ _ L I P),T,<-F.
   destruct (DutEdge.at_edge _ _ _ _ L) as [d [D U]].
   exact (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ D U (proj2 (proj2 (wiring m I))) ltac:(lia)).
 - rewrite <-G. unfold payload. rewrite (input_rename _ _ _ _ _ L I),P,T.
   exact (MatchPipeEdge.rename _ _ _ _ _ L I).
Qed.
Lemma sampled init env s b m :
 DutTrace.legal init env s b -> (m<8)%nat -> powered (env b)=true ->
 take_rename (fst(s b))=true ->
 let st:=fst(s b) in let z:=payload st m in
 width st m=PclenRead.lane_bit (PclenRead.row st (snd (fst z))) (snd z).
Proof.
 intros L I P T st z.
 destruct (Stq.on_trace _ _ _ _ L) as [d [H R]].
 destruct (PipelineLinkRead.read _ _ _ H R I) as [Q [A X]].
 unfold z,payload,st. rewrite (step _ _ _ _ _ L I P),T,(input_rename _ _ _ _ _ L I),P,T.
 change (cut (word st (src m)) 0 1=PclenRead.lane_bit (PclenRead.row st (cut (word st (dkey m+2)) 0 6)) (cut (word st (dkey m+4)) 0 3)).
 change (0<=word st (256309+29*Z.of_nat m)<64) in Q.
 change (0<=word st (256311+29*Z.of_nat m)<8) in A.
 change (word st (src m)=PclenRead.lane_bit (PclenRead.row st (word st (256309+29*Z.of_nat m))) (word st (256311+29*Z.of_nat m))) in X.
 unfold dkey,cut. replace (256307+Z.of_nat m*29+2) with (256309+29*Z.of_nat m) by lia.
 replace (256307+Z.of_nat m*29+4) with (256311+29*Z.of_nat m) by lia.
 change (0<=word st (256309+29*Z.of_nat m)<2^6) in Q. change (0<=word st (256311+29*Z.of_nat m)<2^3) in A.
 rewrite !StqWrite.cut_zero by lia. rewrite X,(Z.mod_small _ _ Q),(Z.mod_small _ _ A).
 unfold PclenRead.lane_bit. apply Z.mod_mod. lia.
Qed.
End PipelineLinkHold.
