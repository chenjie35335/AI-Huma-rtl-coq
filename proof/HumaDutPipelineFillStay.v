From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse
 HumaDutMatchDecodeBus.

Import ExMulCapture.
From Huma Require Import HumaDutPipelineRetryPins.

Import PipelineRetryPins.
From Huma Require Import HumaDutRobFlags.

From Huma Require Import HumaDutPipelineRetryCause.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutPipelineFillPending.
Import ArbBus PipelineFillPending.
From Huma Require Import HumaDutPipelineFillDispatch.
Import PipelineFillDispatch.

From Huma Require Import HumaDutPipelineFillStageBus.
Import PipelineFillStageBus.
From Huma Require Import HumaDutPipelineFillPost.
Import PipelineFillPost.

From Huma Require Import HumaDutPipelineFillPre.
Import PipelineFillPre.
Module PipelineFillStay.
Definition data:=(Cat (Wire 32 (direct (p 268502 871 1239) 32)) (Wire 8 (direct (p 268508 871 1245) 8))).
Definition lowData:=Cat (Cat (Wire 4 (direct (p 268505 871 1242) 4)) (Wire 1 (direct (p 268503 871 1240) 1)))
     (Cat (Wire 512 (direct (p 268504 871 1241) 512)) (Wire 64 (direct (p 268509 871 1246) 64))).
Definition stored:=Cat (Wire 1 (direct v 1))
 (Cat (Cat (Cat (Wire 1 (direct wr 1)) (Wire 2 (direct master 2))) data) lowData).
Definition take:=p 194536 445 883.
Definition inv:=p 194542 451 580.
Definition qual:=p 194543 452 618.
Definition f1:=p 194548 461 196.
Definition f2:=p 194554 465 8.
Definition f3:=p 194555 454 338.
Definition f4:=p 194553 457 947.
Definition f5:=p 194547 457 946.
Lemma check:
 valid stored /\ atwidth take 1 /\ drives pop 625 (VExprCond (op take) (RV.lit 625 0) (expr stored)) /\
 proper 1 (t pop 625 623) /\ proper 1 (t pop 625 624) /\
 drives inv 1 (VExprUniOp VUniNot (tap_expr 1 (t pop 625 623))) /\
 drives qual 1 (la (tap_expr 1 (t pop 625 624)) (op inv)) /\
 atwidth f5 1 /\ drives f1 1 (la (op qual) (op f5)) /\ atwidth f4 1 /\
 drives f2 1 (la (op f1) (op f4)) /\ atwidth f3 1 /\ drives preempt 1 (la (op f2) (op f3)).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Signals.
Variables d st:State.
Hypothesis H:observed d st.
Lemma payload:active st -> flag st (id take)=false ->
 word st (id value_d)=val st stored.
Proof.
 intros [V [W M]] N.
 destruct check as (G&A&B&C&D&E&F&X&T&Y&U&Z&R).
 assert (Zero625:Select.good d st 625 (RV.lit 625 0) 0) by (split;[lia|reflexivity]).
 pose proof (ExLoadResponse.conditional _ _ H _ 625 _ _ _ _ 0 _ ltac:(lia) B
  (tap_bit _ _ H _ _ _ A) Zero625 (evaluate _ _ _ H G)) as Q.
 rewrite N in Q. change (word st (id pop)=val st stored) in Q.
 pose proof (ArbBus.slice d st stored 623 1 (Some (direct wr 1)) H G ltac:(lia) ltac:(lia)
  ltac:(change (623+1<=625);lia) eq_refl) as SW.
 pose proof (ArbBus.slice d st stored 624 1 (Some (direct v 1)) H G ltac:(lia) ltac:(lia)
  ltac:(change (624+1<=625);lia) eq_refl) as SV.
 assert (P:(pick st 1 (t pop 625 623)=?1)=true).
 { change (StqWrite.cut (word st (id pop)) 623 1=?1=true). rewrite Q,SW. exact W. }
 pose proof (logical _ _ H _ _ _ _ _ F (RobFlags.bit_at _ _ H _ D)
  (PipelineRetryCause.invert _ _ H _ _ _ E (RobFlags.bit_at _ _ H _ C))) as L.
 pose proof (logical _ _ H _ _ _ _ _ T L (tap_bit _ _ H _ _ _ X)) as L1.
 pose proof (logical _ _ H _ _ _ _ _ U L1 (tap_bit _ _ H _ _ _ Y)) as L2.
 pose proof (logical _ _ H _ _ _ _ _ R L2 (tap_bit _ _ H _ _ _ Z)) as L3.
 rewrite P in L3.
 assert (En:flag st (id preempt)=false).
 { rewrite (ReadRoute.bit_value _ _ _ _ L3). destruct (pick st 1 (t pop 625 624)=?1);reflexivity. }
 destruct PipelineFillPre.pins as (J&_&_&_&I&O&B0&B1&B2&B3&B4).
 destruct PipelineFillDispatch.pins as (_&J0&_).
 assert (L0:Select.good d st 3 (RV.lit 3 6) 6) by (split;[lia|reflexivity]).
 pose proof (cat d st (op pick1) _ 1 621 _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ J) (Bus.good_tap _ _ H 621 _ ltac:(lia) I)) as F0.
 pose proof (cat d st _ _ 3 622 _ _ ltac:(lia) ltac:(lia) L0 F0) as E0.
 pose proof (ExLoadResponse.conditional _ _ H _ 625 _ _ _ _ _ _ ltac:(lia) B0
    (tap_bit _ _ H _ _ _ J0) E0 (PhysicalPc.get _ _ H _ _ _ _ O)) as Q0.
 rewrite En in Q0. change (word st (id prebus)=word st (id pop)) in Q0.
 assert (Top:(pick st 1 (t prebus 625 624)=?1)=true).
 { change (StqWrite.cut (word st (id prebus)) 624 1=?1=true).
   rewrite Q0,Q,SV. exact V. }
 pose proof (logical _ _ H _ _ _ _ _ B4
   (PipelineRetryCause.invert _ _ H _ _ _ B1 (RobFlags.bit_at _ _ H _ B2))
   (tap_bit _ _ H _ _ _ B3)) as RR.
 rewrite Top in RR.
 rewrite (PipelineFillPost.bus _ _ H),(ReadRoute.bit_value _ _ _ _ RR).
 exact (eq_trans Q0 Q).
Qed.
End Signals.
Theorem persist init env s j:DutTrace.legal init env s (S j) ->
 MatchDecodeBus.powered (env j)=true -> active (fst(s j)) -> flag (fst(s j)) (id take)=false ->
 active (fst(s(S j))).
Proof.
 intros L P Live N.
 destruct layout as (A&B&C&D&E&_).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [H U]].
 pose proof (Capture.capture _ _ _ H U _ _ _ A) as V.
 pose proof (Capture.capture _ _ _ H U _ _ _ B) as W.
 pose proof (Capture.capture _ _ _ H U _ _ _ C) as M.
 change (word (fst(s(S j))) 268510=StqWrite.cut (word (fst(s j)) (id stg)) 624 1) in V.
 change (word (fst(s(S j))) 268506=StqWrite.cut (word (fst(s j)) (id stg)) 623 1) in W.
 change (word (fst(s(S j))) 268507=StqWrite.cut (word (fst(s j)) (id stg)) 621 2) in M.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [G R]].
 pose proof (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ G R D ltac:(lia) (PhysicalPc.get _ _ G _ _ _ _ (width_of _ _ _ E))) as T.
 rewrite P,(payload d _ G Live N) in T.
 change (word (fst(s j)) (id stg)=val (fst(s j)) stored) in T.
 unfold active,flag. rewrite V,W,M,T.
 pose proof (proj1 check) as Good.
 rewrite (ArbBus.slice _ _ stored 624 1 (Some (direct v 1)) G Good ltac:(lia) ltac:(lia)
   ltac:(change (624+1<=625);lia) eq_refl),
  (ArbBus.slice _ _ stored 623 1 (Some (direct wr 1)) G Good ltac:(lia) ltac:(lia)
   ltac:(change (623+1<=625);lia) eq_refl),
  (ArbBus.slice _ _ stored 621 2 (Some (direct master 2)) G Good ltac:(lia) ltac:(lia)
   ltac:(change (621+2<=625);lia) eq_refl). exact Live.
Qed.

End PipelineFillStay.
