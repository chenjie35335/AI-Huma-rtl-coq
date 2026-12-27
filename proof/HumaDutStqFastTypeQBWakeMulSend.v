From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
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
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutReadRoute.
Import PrfEdge.

From Huma Require Import HumaDutExMulMask.
From Huma Require Import HumaDutExMulWinner HumaDutExMulCapture HumaDutStqWrite HumaDutExMul.

From Huma Require Import HumaDutStqFastTypeQBHeldRegister HumaDutStqDataForward.

From Huma Require Import HumaDutExMulComplete HumaDutExMulReady HumaDutExMulAccept
 HumaDutExMulInsert.

From Huma Require Import HumaDutStqFastTypeQBHeldDrain0 HumaDutStqFastTypeQBHeldDrain2 HumaDutStqFastTypeQBHeldMul0 HumaDutStqFastTypeQBHeldMul2 HumaDutExMulIdle.

From Huma Require Import HumaDutStqFastTypeQBWakeMulBit.
From Huma Require Import HumaDutStqFastTypeQBWakeWitness.
From Huma Require Import HumaDutPipelineWakeMulDone HumaDutPipelineWakeMulMask.
Module StqFastTypeQBWakeMulSend.
Definition open_slot st after b := flag after 53563=false \/
 (flag after 89879=false /\ (flag after 236994=true ->
    Z.land (word st (id (PipelineWakeMulMask.data b))) (word after 165934)=0)).
Import ExMulInsert ExMulMask StqFastTypeQBHeldRegister.
Lemma get d st t o w l : observed d st -> valid t -> subfield t o w (id l) 0 -> atwidth l w ->
 StqWrite.cut (data st t) o w=word st (id l).
Proof.
 intros H V X A. destruct (project st _ _ _ _ _ V X) as (_&P&_&E).
 rewrite E,StqWrite.cut_zero by lia. apply Z.mod_small. exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ A)).
Qed.

Lemma send0_when init env s p : DutTrace.legal init env s (S p) -> (0<p)%nat ->
 DutTrace.signal (env p) reset_n_id 1 1 ->
 let st:=fst(s p) in let after:=fst(s(S p)) in
 open_slot st after false -> flag st 52738=true -> word st 236241=1 ->
 StqFastTypeQBWakeWitness.hit_port after (word st 236242).
Proof.
 intros L P R st after N Y E. destruct (Frame.at_edge _ _ _ _ L) as [a J].
 pose proof (PrfEdge.running _ _ _ _ L R) as T. pose proof T as (d&b&H&_).
 fold st after in T. fold after in J. fold st in H.
 pose proof (proj1 (StqFastTypeQBHeldMul0.maintained _ _ _ _ (DutEdge.previous _ _ _ _ L) P)) as G.
 pose proof (proj1 (StqFastTypeQBHeldDrain0.clear _ _ H G)) as K.
 pose proof (StqFastTypeQBWakeMulBit.accepted _ _ _ H ExMulIdle.valid0 (StqFastTypeQBHeldDrain0.back _ _ H G) Y) as A.
 pose proof (ExMulAccept.push0 d st H ExMulAccept.p0 (or_introl eq_refl)
      ExMulAccept.valid0 A K) as I.
 pose proof (ExMulReady.started st after ExMulReady.p0 T ExMulReady.table0 valid00
      (ExMulReady.fresh_bit (word st 324545) (word st 236242) (word st 236259)
        (word st 236241) (word st 52739)) I) as B.
 assert (Clear:PipelineWakeMulDone.clear after false).
 { destruct N as [N|[N M]];[intro Fl;congruence|].
   apply (PipelineWakeMulDone.protect _ _ J _ N).
   pose proof (ExMulInsert.selected _ _ H _ valid00 I) as V.
   cbn [ExMulInsert.next slot00 slot20 id] in V.
   pose proof (PipelineWakeMulMask.latch _ _ (ReadZero.L 324378 381 580) (ReadZero.L 56699 380 147) (ReadZero.L 56711 380 148)
   (ReadZero.L 236934 849 962) T ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate)) as Mask.
   change (word after 236934=StqWrite.cut (word st 56699) 1 32) in Mask. rewrite V in Mask.
   pose proof (get _ _ _ 1 32 (ReadZero.L 52739 23 728) H (proj1 (proj2 (proj2 (proj1 (proj2 (proj2 valid00))))))
       ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;auto)) as K0.
   rewrite K0 in Mask. change (flag after 236994=true -> Z.land (word after 236934) (word after 165934)=0).
   rewrite Mask. exact M. }
 destruct (PipelineWakeMulDone.done a after J ExMulComplete.p0 ExMulComplete.checked0
    (ExMul.pipe0 a after J) Clear B) as [S0 C].
 pose proof (ExMulWinner.winner56669 _ _ J S0) as W.
 pose proof (ExMulInsert.selected _ _ H _ valid00 I) as V.
 cbn [ExMulInsert.next slot00 slot20 id] in V.
 pose proof (StqFastTypeQBWakeMulBit.latch _ _ (ReadZero.L 324378 381 580) (ReadZero.L 56699 380 147) (ReadZero.L 56711 380 148)
   (ReadZero.L 236935 849 963) T ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate)) as EN.
 change (word after 236935=StqWrite.cut (word st 56699) 33 1) in EN.
 pose proof (proj1 (proj2 (ExMulCapture.p0 _ _ T))) as Q.
 change (word after 236936=StqWrite.cut (word st 56699) 34 7) in Q.
 rewrite V in EN,Q.
 pose proof (get _ _ _ 33 1 (ReadZero.L 236241 849 269) H (proj1 (proj2 (proj2 (proj1 (proj2 (proj2 valid00))))))
    ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;auto)) as FEN.
 rewrite FEN in EN.
 pose proof (get _ _ _ 34 7 (ReadZero.L 236242 849 270) H (proj1 (proj2 (proj2 (proj1 (proj2 (proj2 valid00))))))
    ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;auto)) as FQ.
 rewrite FQ in Q.
 pose proof (get _ _ _ 32 1 (ReadZero.L 236935 849 963) J (proj1 (proj2 ExMulWinner.row56667))
    ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;auto)) as FX.
 rewrite <- W in FX.
 pose proof (get _ _ _ 33 7 (ReadZero.L 236936 849 964) J (proj1 (proj2 ExMulWinner.row56667))
    ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;auto)) as FZ.
 rewrite <- W in FZ.
 change (StqWrite.cut (word after 56669) 32 1=word after 236935) in FX.
 change (StqWrite.cut (word after 56669) 33 7=word after 236936) in FZ.
 cbn [id] in EN,Q. rewrite EN,E in FX. rewrite Q in FZ.
 pose proof (proj2 (good_tap _ _ J 1 (Tap 56669 79 (Some 32) 333 390) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as D.
 change (pick after 1 (Tap 56669 79 (Some 32) 333 390)=1) in FX. rewrite FX in D.
 pose proof (tap_bit _ _ J 56672 339 143 ltac:(vm_compute;auto)) as U.
 change (flag after 56672=true) in C. rewrite C in U.
 pose proof (logical _ _ J (ReadZero.L 34851 343 0) (op (ReadZero.L 56672 339 143)) (tap_expr 1 (Tap 56669 79 (Some 32) 333 390)) true true ltac:(vm_compute;reflexivity) U D) as O.
 exists 26%nat. split;[lia|].
 change (flag after 34851 && (StqWrite.cut (word after 56669) 33 7=?word st 236242)=true).
 change (StqWrite.cut (word after 56669) 33 7=word st 236242) in FZ.
 rewrite FZ,Z.eqb_refl,andb_true_r. exact (ReadRoute.bit_value _ _ _ _ O).
Qed.
Lemma send0_port init env s p : DutTrace.legal init env s (S p) -> (0<p)%nat ->
 DutTrace.signal (env p) reset_n_id 1 1 ->
 let st:=fst(s p) in let after:=fst(s(S p)) in
 flag after 53563=false -> flag st 52738=true -> word st 236241=1 ->
 StqFastTypeQBWakeWitness.hit_port after (word st 236242).
Proof.
 intros L P R st after N. exact (send0_when _ _ _ _ L P R (or_introl N)).
Qed.
Lemma send0 init env s p : DutTrace.legal init env s (S p) -> (0<p)%nat ->
 DutTrace.signal (env p) reset_n_id 1 1 ->
 let st:=fst(s p) in let after:=fst(s(S p)) in
 flag after 53563=false -> flag st 52738=true -> word st 236241=1 ->
 StqDataForward.fast after (word st 236242)=true.
Proof.
 intros H0 H1 H2 st after H3 H4 H5. apply StqFastTypeQBWakeWitness.fast.
 exact (send0_port _ _ _ _ H0 H1 H2 H3 H4 H5).
Qed.

Lemma send2_when init env s p : DutTrace.legal init env s (S p) -> (0<p)%nat ->
 DutTrace.signal (env p) reset_n_id 1 1 ->
 let st:=fst(s p) in let after:=fst(s(S p)) in
 open_slot st after true -> flag st 52825=true -> word st 236763=1 ->
 StqFastTypeQBWakeWitness.hit_port after (word st 236764).
Proof.
 intros L P R st after N Y E. destruct (Frame.at_edge _ _ _ _ L) as [a J].
 pose proof (PrfEdge.running _ _ _ _ L R) as T. pose proof T as (d&b&H&_).
 fold st after in T. fold after in J. fold st in H.
 pose proof (proj1 (StqFastTypeQBHeldMul2.maintained _ _ _ _ (DutEdge.previous _ _ _ _ L) P)) as G.
 pose proof (proj1 (StqFastTypeQBHeldDrain2.clear _ _ H G)) as K.
 pose proof (StqFastTypeQBWakeMulBit.accepted _ _ _ H ExMulIdle.valid2 (StqFastTypeQBHeldDrain2.back _ _ H G) Y) as A.
 pose proof (ExMulAccept.push0 d st H ExMulAccept.p2 (or_intror eq_refl)
      ExMulAccept.valid2 A K) as I.
 pose proof (ExMulReady.started st after ExMulReady.p2 T ExMulReady.table2 valid20
      (ExMulReady.fresh_bit (word st 324233) (word st 236764) (word st 236781)
        (word st 236763) (word st 52826)) I) as B.
 assert (Clear:PipelineWakeMulDone.clear after true).
 { destruct N as [N|[N M]];[intro Fl;congruence|].
   apply (PipelineWakeMulDone.protect _ _ J _ N).
   pose proof (ExMulInsert.selected _ _ H _ valid20 I) as V.
   cbn [ExMulInsert.next slot00 slot20 id] in V.
   pose proof (PipelineWakeMulMask.latch _ _ (ReadZero.L 324038 381 583) (ReadZero.L 56783 380 150) (ReadZero.L 56796 380 151)
   (ReadZero.L 236947 849 975) T ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate)) as Mask.
   change (word after 236947=StqWrite.cut (word st 56783) 1 32) in Mask. rewrite V in Mask.
   pose proof (get _ _ _ 1 32 (ReadZero.L 52826 23 733) H (proj1 (proj2 (proj2 (proj1 (proj2 (proj2 valid20))))))
       ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;auto)) as K0.
   rewrite K0 in Mask. change (flag after 236994=true -> Z.land (word after 236947) (word after 165934)=0).
   rewrite Mask. exact M. }
 destruct (PipelineWakeMulDone.done a after J ExMulComplete.p2 ExMulComplete.checked2
    (ExMul.pipe2 a after J) Clear B) as [S0 C].
 pose proof (ExMulWinner.winner56752 _ _ J S0) as W.
 pose proof (ExMulInsert.selected _ _ H _ valid20 I) as V.
 cbn [ExMulInsert.next slot00 slot20 id] in V.
 pose proof (StqFastTypeQBWakeMulBit.latch _ _ (ReadZero.L 324038 381 583) (ReadZero.L 56783 380 150) (ReadZero.L 56796 380 151)
   (ReadZero.L 236948 849 976) T ltac:(vm_compute;repeat constructor;discriminate) ltac:(vm_compute;repeat constructor;discriminate)) as EN.
 change (word after 236948=StqWrite.cut (word st 56783) 33 1) in EN.
 pose proof (proj1 (proj2 (ExMulCapture.p2 _ _ T))) as Q.
 change (word after 236949=StqWrite.cut (word st 56783) 34 7) in Q.
 rewrite V in EN,Q.
 pose proof (get _ _ _ 33 1 (ReadZero.L 236763 849 791) H (proj1 (proj2 (proj2 (proj1 (proj2 (proj2 valid20))))))
    ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;auto)) as FEN.
 rewrite FEN in EN.
 pose proof (get _ _ _ 34 7 (ReadZero.L 236764 849 792) H (proj1 (proj2 (proj2 (proj1 (proj2 (proj2 valid20))))))
    ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;auto)) as FQ.
 rewrite FQ in Q.
 pose proof (get _ _ _ 32 1 (ReadZero.L 236948 849 976) J (proj1 (proj2 ExMulWinner.row56750))
    ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;auto)) as FX.
 rewrite <- W in FX.
 pose proof (get _ _ _ 33 7 (ReadZero.L 236949 849 977) J (proj1 (proj2 ExMulWinner.row56750))
    ltac:(vm_compute;repeat split;auto;try discriminate) ltac:(vm_compute;auto)) as FZ.
 rewrite <- W in FZ.
 change (StqWrite.cut (word after 56752) 32 1=word after 236948) in FX.
 change (StqWrite.cut (word after 56752) 33 7=word after 236949) in FZ.
 cbn [id] in EN,Q. rewrite EN,E in FX. rewrite Q in FZ.
 pose proof (proj2 (good_tap _ _ J 1 (Tap 56752 79 (Some 32) 333 392) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate))) as D.
 change (pick after 1 (Tap 56752 79 (Some 32) 333 392)=1) in FX. rewrite FX in D.
 pose proof (tap_bit _ _ J 56756 339 154 ltac:(vm_compute;auto)) as U.
 change (flag after 56756=true) in C. rewrite C in U.
 pose proof (logical _ _ J (ReadZero.L 34857 343 3) (op (ReadZero.L 56756 339 154)) (tap_expr 1 (Tap 56752 79 (Some 32) 333 392)) true true ltac:(vm_compute;reflexivity) U D) as O.
 exists 21%nat. split;[lia|].
 change (flag after 34857 && (StqWrite.cut (word after 56752) 33 7=?word st 236764)=true).
 change (StqWrite.cut (word after 56752) 33 7=word st 236764) in FZ.
 rewrite FZ,Z.eqb_refl,andb_true_r. exact (ReadRoute.bit_value _ _ _ _ O).
Qed.
Lemma send2_port init env s p : DutTrace.legal init env s (S p) -> (0<p)%nat ->
 DutTrace.signal (env p) reset_n_id 1 1 ->
 let st:=fst(s p) in let after:=fst(s(S p)) in
 flag after 53563=false -> flag st 52825=true -> word st 236763=1 ->
 StqFastTypeQBWakeWitness.hit_port after (word st 236764).
Proof.
 intros L P R st after N. exact (send2_when _ _ _ _ L P R (or_introl N)).
Qed.
Lemma send2 init env s p : DutTrace.legal init env s (S p) -> (0<p)%nat ->
 DutTrace.signal (env p) reset_n_id 1 1 ->
 let st:=fst(s p) in let after:=fst(s(S p)) in
 flag after 53563=false -> flag st 52825=true -> word st 236763=1 ->
 StqDataForward.fast after (word st 236764)=true.
Proof.
 intros H0 H1 H2 st after H3 H4 H5. apply StqFastTypeQBWakeWitness.fast.
 exact (send2_port _ _ _ _ H0 H1 H2 H3 H4 H5).
Qed.
End StqFastTypeQBWakeMulSend.
