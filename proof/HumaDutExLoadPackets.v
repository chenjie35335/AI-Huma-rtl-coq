From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadPaths HumaDutExLoadResponse.
Import ExLoadResponse.
Module ExLoadPackets.
Definition packets := [
  ((Packet (L 95686 501 765) true (L 95681 502 935) (L 95677 502 502) (L 95675 620 627) (L 95678 502 503) (L 95679 502 504) (L 95535 619 239)),
   (Packet (L 95701 431 433) false (L 95696 436 907) (L 95692 433 604) (L 95690 443 424) (L 95693 433 605) (L 95695 433 606) (L 95689 440 555)));
  ((Packet (L 95645 501 769) true (L 95640 503 39) (L 95636 502 517) (L 95634 620 626) (L 95638 502 518) (L 95639 502 519) (L 95530 619 238)),
   (Packet (L 95662 431 434) false (L 95657 436 914) (L 95652 433 612) (L 95651 443 426) (L 95654 433 613) (L 95656 433 614) (L 95649 440 559)));
  ((Packet (L 95603 501 773) true (L 95598 503 178) (L 95593 502 532) (L 95592 620 625) (L 95595 502 533) (L 95597 502 534) (L 95524 619 237)),
   (Packet (L 95619 431 435) false (L 95614 436 921) (L 95610 433 620) (L 95608 443 428) (L 95611 433 621) (L 95613 433 622) (L 95607 440 563)));
  ((Packet (L 95560 501 777) true (L 95555 503 317) (L 95551 502 547) (L 95549 620 624) (L 95553 502 548) (L 95554 502 549) (L 95519 619 236)),
   (Packet (L 95578 431 436) false (L 95572 436 928) (L 95568 433 628) (L 95566 443 430) (L 95570 433 629) (L 95571 433 630) (L 95565 440 567)))].
Definition connects (src:line->tap) c p :=
  ExLoadResponse.certified p /\
  src (en c) = direct (enabled p) 1 /\ src (tag c) = direct (dest p) 7 /\
  src (data c) = direct (result_word p) 32 /\
  src (deps c) = depends p /\ src (rob c) = number p.
Definition relates c ps := connects primary c (fst ps) /\ connects secondary c (snd ps).
Lemma checks : Forall2 relates ExLoadPaths.channels packets.
Proof. do 4 (apply Forall2_cons; [vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition route st c (ps:packet*packet) :=
  if flag st (id (ld c)) then Some (fst ps)
  else if flag st (id (sc c)) then Some (snd ps) else None.
Definition source st c ps :=
  match route st c ps with
  | Some p => word st (id (reply p))
  | None => 0
  end.
Definition chosen st c ps (f:packet->Z) :=
  match route st c ps with Some p => f p | None => 0 end.
Definition facts st c ps :=
  flag st (id (valid c)) = active st c /\
  word st (id (out (tag c))) = chosen st c ps (target_tag st) /\
  word st (id (out (en c))) = Z.b2z (negb (word st (id (out (tag c))) =? 0)) /\
  word st (id (out (deps c))) = chosen st c ps (fun p => pick st 32 (depends p)) /\
  word st (id (out (rob c))) = chosen st c ps (fun p => pick st 7 (number p)) /\
  word st (id (out (data c))) = chosen st c ps (target_data st) /\
  (word st (id (out (en c))) = 1 ->
   flag st (id (valid c)) = true /\ word st (id (out (data c))) = source st c ps).
Lemma bypass st p : Z.b2z (negb (target_tag st p =? 0)) = 1 ->
  target_data st p = word st (id (reply p)).
Proof. unfold target_tag,target_data. destruct (blocked st p);[discriminate|reflexivity]. Qed.
Lemma decode d st c ps : observed d st -> result st c -> relates c ps -> facts st c ps.
Proof.
  intros H (V & E & T & D & P & R) [(L & A & B & C & F & G) (S & I & J & K & U & W)].
  destruct (packet_value d st H _ L) as [X [Y Z0]].
  destruct (packet_value d st H _ S) as [X1 [Y1 Z1]].
  unfold facts. rewrite V,E,T,D,P,R. unfold select,chosen,source,route,active.
  rewrite A,B,C,F,G,I,J,K,U,W. cbn [pick key offset direct].
  rewrite X,Y,Z0,X1,Y1,Z1.
  destruct (flag st (id (ld c))), (flag st (id (sc c))); repeat split; try discriminate;apply bypass;assumption.
Qed.
Theorem on_trace start env snapshots j : DutTrace.legal start env snapshots j ->
  Forall2 (facts (fst (snapshots j))) ExLoadPaths.channels packets.
Proof.
  intro L. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (ExLoadPaths.on_trace _ _ _ _ L) as V. pose proof checks as C.
  revert V. induction C as [|c p cs ps R M IH];intro V;[constructor|].
  inversion V; subst. constructor;[eapply decode;eassumption|apply IH;assumption].
Qed.
End ExLoadPackets.
