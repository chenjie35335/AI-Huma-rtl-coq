From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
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

From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.
From Huma Require Import HumaDutExMulCapture HumaDutCapture.
From Huma Require Import HumaDutRobFlags.

From Huma Require Import HumaDutStatusBits.
Import ExMulCapture.
From Huma Require Import HumaDutPipelineWriteCache HumaDutPipelineWritePort.
Import PipelineWriteCache PipelineWritePort.
From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutPipelineWriteBits HumaDutReclaim.
Import PipelineWriteBits.
Module PipelineWriteValid.
Definition slotV:=L 271522 874 270.
Definition oldV:=L 271482 874 230.
Definition retryV:=L 271518 874 266.
Definition order:=pack7 (L 177667 159 194) (L 177650 523 177) (L 177635 523 172)
  (L 177619 812 690) (L 177604 804 441) (L 177590 804 434) (L 177575 804 417).
Definition pending:=pack7 (L 327368 816 806) (L 327373 816 807) (L 327378 816 808)
  (L 327383 816 809) (L 327388 816 810) (L 327393 816 811) (L 327398 816 812).
Definition resend:=pack7 (L 177566 102 240) (L 177561 102 239) (L 177556 102 238)
  (L 177551 102 229) (L 177545 102 228) (L 177540 102 227) (L 177534 102 226).
Definition preset:=ArbBus.Cat (ArbBus.Zero 3) (ArbBus.Wire 4 (direct (L 177994 818 430) 4)).
Definition rise:=L 178000 814 192.
Definition busy st i:=nthBit st (id slotV) i.
Definition waiting st i:=nthBit st (id oldV) i.
Definition rewind st i:=nthBit st (id retryV) i.
Definition start st i:=nthBit st (id rise) i.
Lemma layout: ArbBus.valid order /\ ArbBus.valid pending /\ ArbBus.valid resend /\ ArbBus.valid preset /\
 drives rise 7 (VExprBinOp VBinBAnd (ArbBus.expr resend) (node 177999)) /\ atwidth (L 177999 812 692) 7 /\
 drives (L 178569 818 722) 7 (VExprBinOp VBinBOr (ArbBus.expr order) (ArbBus.expr preset)) /\
 drives (L 327403 818 908) 7 (keep 7 (node 178569)) /\
 Capture.ff 7 (direct slotV 7) (direct (L 327403 818 908) 7) /\
 drives (L 327399 817 32) 7 (keep 7 (ArbBus.expr pending)) /\
 Capture.ff 7 (direct oldV 7) (direct (L 327399 817 32) 7).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma exposed d st i l:
 observed d st -> (14<=i<18)%nat -> ArbBus.field resend (Z.of_nat i-14) 1=Some (Some (direct l 1)) ->
 start st i=true -> flag st (id l)=true.
Proof.
 intros H I E. destruct layout as (_&_&V&_&A&B&_).
 unfold start,nthBit. rewrite (drive d st rise _ (node 177999) true _ _ H (ArbBus.evaluate _ _ _ H V)
   (PhysicalPc.get _ _ H _ _ _ _ B) A),Z.land_spec,(out _ _ _ _ _ H I V eq_refl E).
 intro F. exact (proj1 (andb_prop _ _ F)).
Qed.
Lemma active init env s j i l q:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 ArbBus.field order (Z.of_nat i-14) 1=Some (Some (direct l 1)) ->
 busy (fst(s(S j))) i=true -> packet (word (fst(s(S j))) (id (slot i))) q ->
 (0<j)%nat /\ flag (fst(s j)) (id l)=true.
Proof.
 intros L I F G P. destruct layout as (V&_&_&B&_&_&M&N&C&_).
 destruct (clocked _ _ _ _ i _ _ (ReadZero.L 178569 818 722) L I C N (width_of _ _ _ M) G) as [J [_ T]].
 split;[exact J|].
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 unfold nthBit in T. rewrite (drive d _ (ReadZero.L 178569 818 722) _ _ false _ _ H (ArbBus.evaluate _ _ _ H V)
  (ArbBus.evaluate _ _ _ H B) M),Z.lor_spec,(out _ _ _ _ _ H I V eq_refl F) in T.
 destruct (orb_prop _ _ T) as [Y|Y];[exact Y|].
 change (Z.testbit (parts 0 (word (fst(s j)) 177994) 3 4) (Z.of_nat i-14)=true) in Y.
 rewrite StatusBits.part_bit in Y by lia.
 rewrite (proj2 (Z.ltb_lt (Z.of_nat i-14) 4) ltac:(lia)) in Y.
 rewrite <-Reclaim.extract in Y by lia. change (pick (fst(s j)) 1 (pf i)=?1=true) in Y.
 destruct (checked _ I) as (R&X&Q&W&_).
 pose proof (Capture.capture _ _ _ H U _ _ _ R) as S0.
 change (word (fst(s(S j))) (id (slot i))=word (fst(s j)) (id (data (row i)))) in S0.
 rewrite S0,(ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ 2147483648 _ ltac:(lia) X
   (RobFlags.bit_at _ _ H _ Q) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ W))),Y in P.
 exfalso. assert (D0:~packet 2147483648 q) by (intros [D _];vm_compute in D;discriminate). exact (D0 P).
Qed.
End PipelineWriteValid.
