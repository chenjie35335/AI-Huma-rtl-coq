From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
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

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse
 HumaDutMatchDecodeBus.

From Huma Require Import HumaDutFrame HumaDutSelect HumaDutPack HumaDutPtwNext HumaDutMatchPipeEdge HumaDutMatchFtqLogic
 HumaDutRobFlags HumaDutReadTree HumaDutPtwNextDirect HumaDutNpcDeepIqBranch HumaDutExMulMask.
Import Frame Select Pack.
From Huma Require Import HumaDutWbRobLanes HumaDutPipelineLoadPfFlags HumaDutPipelineLoadPfPort
 HumaDutExLoadObserver HumaDutExLoadFinal HumaDutExLoadResponse HumaDutExLoadQueue HumaDutExLoadArray
 HumaDutNpcDeepLdMask HumaDutNpcDeepLdBound HumaDutNpcDeepLdAg HumaDutPipelineLoadPaVa
 HumaDutLdOwnerRead HumaDutNpcDeepLdIqLsuFault HumaDutStqWrite HumaDutStore.
Module PipelineDiagLoadPins.
Import NpcDeepLdMask.
Definition outp (i:nat):=nth (i-6)%nat [
 (L 57539 622 501);
 (L 57550 623 16);
 (L 57561 623 53);
 (L 57572 623 90)] (L 0 0 0).
Definition side (i:nat):=nth (i-6)%nat [
 (L 57538 505 540);
 (L 57549 505 499);
 (L 57560 505 494);
 (L 57571 505 489)] (L 0 0 0).
Definition leftp (i:nat):=nth (i-6)%nat [
 (L 282587 502 552);
 (L 282561 502 537);
 (L 282535 502 522);
 (L 282511 502 507)] (L 0 0 0).
Definition rightp (i:nat):=nth (i-6)%nat [
 (L 282586 621 714);
 (L 282560 621 715);
 (L 282534 621 716);
 (L 282510 621 717)] (L 0 0 0).
Definition reply (i:nat):=nth (i-6)%nat [
 (L 95549 620 624);
 (L 95592 620 625);
 (L 95634 620 626);
 (L 95675 620 627)] (L 0 0 0).
Definition ld (i:nat):=nth (i-6)%nat [
 (L 95506 298 1088);
 (L 95508 298 1089);
 (L 95510 298 1090);
 (L 95512 298 1091)] (L 0 0 0).
Definition datareg (i:nat):=nth (i-6)%nat [
 (L 95560 501 777);
 (L 95603 501 773);
 (L 95645 501 769);
 (L 95686 501 765)] (L 0 0 0).
Definition othera (i:nat):=nth (i-6)%nat [
 (L 282581 436 932);
 (L 282554 436 925);
 (L 282529 436 918);
 (L 282505 436 911)] (L 0 0 0).
Definition otherb (i:nat):=nth (i-6)%nat [
 (L 282578 451 191);
 (L 282552 451 190);
 (L 282527 451 189);
 (L 282502 451 188)] (L 0 0 0).
Definition otherc (i:nat):=nth (i-6)%nat [
 (L 95519 619 236);
 (L 95524 619 237);
 (L 95530 619 238);
 (L 95535 619 239)] (L 0 0 0).
Definition otherr (i:nat):=nth (i-6)%nat [
 (L 282572 436 930);
 (L 282545 436 923);
 (L 282521 436 916);
 (L 282496 436 909)] (L 0 0 0).
Definition pf (i:nat):=nth (i-6)%nat [
 (L 282593 502 553);
 (L 282566 502 538);
 (L 282539 502 523);
 (L 282515 502 508)] (L 0 0 0).

Definition reader b:=nth (9-b)%nat ports c0.
Definition addr st b:=ExLoadQueue.address st (data (reader b)).
Definition rob b:=WbRobLanes.address (PipelineLoadPfPort.lane b).
Definition flagtap b:=t (datareg b) 185 68.
Definition vatap b:=t (datareg b) 185 103.
Definition robtap b:=t (datareg b) 185 178.
Definition chosen b l r:=VExprCond (op (ld b)) l (op r).
Definition wires b:=
 drives (outp b) 32 (VExprCond (op (side b)) (op(leftp b)) (op(rightp b))) /\
 drives (leftp b) 32 (chosen b (tap_expr 32 (vatap b)) (othera b)) /\
 drives (rightp b) 32 (chosen b (op (reply b)) (otherb b)) /\
 drives (reply b) 32 (VExprCond (tap_expr 1 (flagtap b)) (tap_expr 32 (vatap b)) (op (otherc b))) /\
 drives (rob b) 7 (chosen b (tap_expr 7 (robtap b)) (otherr b)) /\
 drives (pf b) 1 (VExprCond (op (ld b)) (tap_expr 1 (flagtap b)) (RV.lit 1 0)) /\
 atwidth (othera b) 32 /\ atwidth (otherb b) 32 /\ atwidth (otherc b) 32 /\ atwidth (otherr b) 7 /\
 atwidth (ld b) 1 /\ atwidth (side b) 1 /\ proper 32 (vatap b) /\ proper 7 (robtap b) /\ proper 1 (flagtap b) /\
 id (ld b)=id (fire (reader b)) /\ (forall st,PipelineLoadPfFlags.fault st b=flag st (id(pf b))).
Lemma table b:(6<=b<10)%nat -> wires b.
Proof.
 intro I. assert (b=6%nat \/ b=7%nat \/ b=8%nat \/ b=9%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;repeat constructor;discriminate.
Qed.
Lemma uncons {A B:Type} (R:A->B->Prop) x y xs ys:Forall2 R (x::xs) (y::ys) -> R x y /\ Forall2 R xs ys.
Proof. intro T. inversion T;auto. Qed.
Lemma bank init env s k b:DutTrace.legal init env s k -> (6<=b<10)%nat ->
 let st:=fst(s k) in 0<=addr st b<64 /\ word st (id(datareg b))=ExLoadArray.item st (addr st b) /\ In (reader b) ports.
Proof.
 intros L I st. pose proof (ExLoadObserver.on_trace _ _ _ _ L) as A.
 assert (b=6%nat \/ b=7%nat \/ b=8%nat \/ b=9%nat) as [->|[->|[->| ->]]] by lia.
 - do 3 (apply uncons in A as [_ A]). apply uncons in A as [[Q [Y _]] _].
   exact (conj Q (conj Y (or_intror (or_intror (or_intror (or_introl eq_refl)))))).
 - do 2 (apply uncons in A as [_ A]). apply uncons in A as [[Q [Y _]] _].
   exact (conj Q (conj Y (or_intror (or_intror (or_introl eq_refl))))).
 - apply uncons in A as [_ A]. apply uncons in A as [[Q [Y _]] _].
   exact (conj Q (conj Y (or_intror (or_introl eq_refl)))).
 - apply uncons in A as [[Q [Y _]] _]. exact (conj Q (conj Y (or_introl eq_refl))).
Qed.
End PipelineDiagLoadPins.
