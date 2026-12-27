From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExMulMask.
From Huma Require Import HumaDutExMulWinner HumaDutExMulCapture HumaDutCapture HumaDutStqWrite.
From Huma Require Import HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutStqFastTypeQBWakeMulPick HumaDutStqFastTypeQBWakeMulSelect.
Module StqFastTypeQBWakeMulReg.
Import ExMulMask ExMulCapture StqFastTypeQBWakeMulPick StqFastTypeQBWakeMulSelect.
Definition m (b:bool):=if b then L 7316 525 290 else L 7304 525 288.
Definition n (b:bool):=if b then L 7317 538 123 else L 7305 538 122.
Definition fire (b:bool):=if b then L 7319 539 694 else L 7307 539 693.
Definition low (b:bool):=if b then L 7320 527 208 else L 7308 527 206.
Definition key_ (b:bool):=if b then L 244929 855 78 else L 244927 855 76.
Definition live (b:bool):=if b then L 244930 855 79 else L 244928 855 77.
Definition ft (b:bool):=if b then L 273509 541 40 else L 273517 541 39.
Definition kt (b:bool):=if b then L 273507 532 45 else L 273516 532 43.
Definition msg b:=Cat (Pin 7 (ReadZero.t (mux b) 39 32)) (Pin 32 (direct (low b) 32)).
Lemma wired b :
 atwidth (any_ b) 1 /\ atwidth (n b) 1 /\
 drives (m b) 1 (la (op (any_ b)) (node 53168)) /\
 drives (fire b) 1 (la (op (m b)) (op (n b))) /\
 valid (msg b) /\
 drives (ft b) 1 (ReadZero.keep 1 (op (fire b))) /\
 drives (kt b) 39 (ReadZero.keep 39 (expr (msg b))) /\
 Capture.ff 1 (direct (live b) 1) (direct (ft b) 1) /\
 Capture.ff 39 (direct (key_ b) 39) (direct (kt b) 39).
Proof. destruct b;vm_compute;repeat split;auto;try discriminate. Qed.
Definition top st k:=StqWrite.cut (word st (id k)) 32 7.
Lemma full a b : 0<=a<128 -> StqWrite.cut (parts a b 7 32) 32 7=a.
Proof.
 intros A. rewrite StqWrite.cut_split by lia. change (StqWrite.cut a 0 7=a).
 rewrite StqWrite.cut_zero by lia. exact (Z.mod_small _ _ A).
Qed.
Lemma registered d st a next b rst :
 observed d st -> observed a st -> DutEdge.updates a st next -> PhysicalGuard.read d st 2 rst ->
 flag next (id (live b))=true -> rst=true /\ picked st b /\ top next (key_ b)=top st (mux b).
Proof.
 intros H J U R A. destruct (wired b) as (V&N&M&F&T&X&Y&P&Q).
 pose proof (Capture.capture _ _ _ J U _ _ _ P) as Z. change (word next (id (live b))=word st (id (ft b))) in Z.
 unfold flag in A. rewrite Z in A. change (flag st (id (ft b))=true) in A.
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ F)) as G.
 assert (C:PhysicalGuard.read d st (id (ft b)) (rst && flag st (id (fire b)))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ X). unfold ev,ReadZero.keep,op,node,RV.resize,RV.cast.
   cbn [evalExpr]. unfold PhysicalGuard.read in G,R. rewrite G,R. destruct rst,(flag st (id (fire b)));reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ C),andb_true_iff in A.
 destruct A as [-> A]. split;[reflexivity|]. split.
 - pose proof (proj1 (StqFastTypeQBHeldFeedback.high _ _ H _ _ _ F (width_of _ _ _ M) N A)) as G0.
   exact (selected _ _ _ H (proj1 (StqFastTypeQBHeldFeedback.high _ _ H _ _ (L 53168 288 67) M V ltac:(vm_compute;auto) G0))).
 - pose proof (Capture.capture _ _ _ J U _ _ _ Q) as K. change (word next (id (key_ b))=word st (id (kt b))) in K.
   pose proof (ExMulMask.payload _ _ H _ T) as B. change (Select.good d st 39 (expr (msg b)) (data st (msg b))) in B.
   pose proof (LoadLogic.mux _ _ H _ _ _ 39 _ _ _ _ _ 0 Y ltac:(lia) R B ltac:(split;[lia|reflexivity])) as D.
   pose proof (ExMulWinner.read_word _ _ H _ _ _ (width_of _ _ _ Y) D) as E.
   unfold top at 1. rewrite K,E.
   change (StqWrite.cut (parts (top st (mux b)) (word st (id (low b))) 7 32) 32 7=top st (mux b)).
   apply full. exact (proj1 (good_tap _ _ H 7 _ ltac:(lia) (proj2 (proj1 (proj2 (proj2 T)))))).
Qed.
End StqFastTypeQBWakeMulReg.
