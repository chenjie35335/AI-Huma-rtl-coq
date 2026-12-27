From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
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

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutArbBus HumaDutExLoadMux.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutPipelineRpPins HumaDutCapture HumaDutMatchDecodeBus.
Module PipelineRpFlops.
Import PipelineRpPins.
Definition posn st i:=word st (247225+Z.of_nat i).
Definition resident st i:=StqWrite.cut (word st 247230) (Z.of_nat i) 1=1.
Definition take st i:=flag st (id (taken i)).
Definition mux_live:=L 157541 575 330.
Definition latch_live:=L 331945 578 320.
Definition data f (i:nat):=ArbBus.Wire 1 (ExLoadMux.direct (f i) 1).
Definition four (f:nat->link):=ArbBus.Cat (ArbBus.Cat (data f 3%nat) (data f 2%nat)) (ArbBus.Cat (data f 1%nat) (data f 0%nat)).
Definition legal i:=
 Capture.ff 6 (ExLoadMux.direct (pos i) 6) (ExLoadMux.direct (latch i) 6) /\
 drives (latch i) 6 (VExprCond (op (taken i)) (op (next_addr i)) (op (pos i))) /\
 atwidth (taken i) 1 /\ atwidth (next_addr i) 6 /\ atwidth (pos i) 6 /\ id (pos i)=247225+Z.of_nat i.
Lemma wiring i:(i<4)%nat -> legal i.
Proof. intros I. do 4 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma address init env s k i : DutTrace.legal init env s (S k) -> (i<4)%nat ->
 let st:=fst(s k) in posn (fst(s(S k))) i=if take st i then word st (id (next_addr i)) else posn st i.
Proof.
 intros L I st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]]. fold st in H,U.
 destruct (wiring _ I) as (F&M&A&B&C&D). unfold posn. rewrite <- D.
 pose proof (LoadLogic.mux d st H _ _ _ _ _ _ _ _ _ _ M ltac:(lia) (tap_bit _ _ H _ _ _ A)
   (PhysicalPc.get _ _ H _ _ _ _ B) (PhysicalPc.get _ _ H _ _ _ _ C)) as [_ X].
 exact (eq_trans (Capture.capture _ _ _ H U _ _ _ F)
   (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ M) X)).
Qed.
Lemma vi:Capture.ff 4 (ExLoadMux.direct (resident_id O) 4) (ExLoadMux.direct latch_live 4) /\
 drives latch_live 4 (VExprCond (node 2) (op mux_live) (RV.lit 4 0)) /\
 drives mux_live 4 (VExprBinOp VBinBOr (ArbBus.expr (four kept)) (ArbBus.expr (four taken))) /\
 ArbBus.valid (four kept) /\ ArbBus.valid (four taken).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma merged d st a b x y :
 observed d st -> drives mux_live 4 (VExprBinOp VBinBOr a b) ->
 Select.good d st 4 a x -> Select.good d st 4 b y ->
 Select.good d st 4 (op mux_live) (Z.lor x y mod 2^4).
Proof.
 intros H T [X P] [Y Q]. assert (B:0<=Z.lor x y mod 2^4<2^4) by (apply Z.mod_pos_bound;lia).
 split;[exact B|]. apply (Frame.compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[lia|exact B|].
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
 change (Sret (HMapBits (szBOr (Build_SZ x 4 false) (Build_SZ y 4 false))) = value 4 (Z.lor x y mod 2^4)).
 unfold szBOr,szNorm,szNormZ. cbn [zof szof snof].
 rewrite Z.max_id, !Z.mod_mod by lia. rewrite <- (Z.land_ones (Z.lor x y) 4),Z.land_lor_distr_l,!Z.land_ones by lia. reflexivity.
Qed.
Lemma next init env s k:DutTrace.legal init env s (S k) ->
 let st:=fst(s k) in word (fst(s(S k))) 247230=if MatchDecodeBus.powered (env k)
 then Z.lor (ArbBus.val st (four kept)) (ArbBus.val st (four taken)) mod 2^4 else 0.
Proof.
 intros L st. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]]. fold st in H,U.
 destruct vi as (F&M&A&B&C). pose proof (merged _ _ _ _ _ _ H A
   (ArbBus.evaluate _ _ _ H B) (ArbBus.evaluate _ _ _ H C)) as Q.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [f [J P]].
 pose proof (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ A) (proj2 Q)) as V.
 pose proof (PhysicalPc.get _ _ J _ _ _ _ (width_of _ _ _ A)) as Z.
 fold st in Z. rewrite V in Z.
 assert (Z0:Select.good f st 4 (RV.lit 4 0) 0) by (split;[cbn;lia|reflexivity]).
 pose proof (LoadLogic.mux f st J _ _ _ _ _ _ _ _ _ _ M ltac:(lia) P Z Z0) as [_ X].
 exact (eq_trans (Capture.capture _ _ _ H U _ _ _ F)
   (ExLoadMux.write _ _ J _ _ _ (width_of _ _ _ M) X)).
Qed.
End PipelineRpFlops.
