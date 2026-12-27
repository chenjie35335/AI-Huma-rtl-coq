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
From Huma Require Import HumaDutExLoadMaskCore HumaDutExLoadTree HumaDutExLoadSteps HumaDutExLoadOrder
  HumaDutExLoadAudit HumaDutExLoadTimeline HumaDutExLoadLatest HumaDutExLoadLast
  HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadResponse HumaDutExLoadPackets
  HumaDutExLoadFinal HumaDutExLoadQueue HumaDutExLoadObserver HumaDutExLoadWidth
  HumaDutExLoadArray HumaDutExLoadValue HumaStore.
Module ExLoadOrigin.
Import ExLoadMux ExLoadResponse ExLoadFinal ExLoadObserver ExLoadSteps ExLoadAudit.
Definition branch := (ExLoadMux.channel * lane * path)%type.
Definition branches := List.combine (List.combine ExLoadPaths.channels sources) paths.
Definition gate x c issue defer first second :=
  atwidth issue 1 /\ atwidth defer 1 /\ atwidth (ld c) 1 /\
  drives first 1 (la (op issue) (op (ld c))) /\
  drives second 1 (VExprUniOp VUniNot (op defer)) /\
  drives (trigger x) 1 (la (op first) (op second)).
Definition wired (r:stage*operation) (z:branch) :=
  let c := fst (fst z) in let s := snd (fst z) in
  let p := snd r in
  ExLoadMask.address (selector p) = direct (out (rob c)) 7 /\
  is_load (fst (fst s)) = true /\
  (match act p with Write b => ExLoadTree.meta b = ExLoadObserver.history (snd z) | _ => False end) /\
  exists issue defer first second, gate (fst r) c issue defer first second.
Definition rows := List.combine ExLoadOrder.stages operations.
Lemma table : Forall2 wired (skipn 8 rows) branches.
Proof.
  apply Forall2_cons.
  { refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
    exists (L 53492 510 1174),(L 282513 508 474),(L 176943 513 28),(L 176944 510 1173).
    vm_compute;repeat constructor;discriminate. }
  apply Forall2_cons.
  { refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
    exists (L 53485 510 1177),(L 282537 508 478),(L 176924 513 30),(L 176925 510 1176).
    vm_compute;repeat constructor;discriminate. }
  apply Forall2_cons.
  { refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
    exists (L 53477 510 1180),(L 282564 508 482),(L 176905 513 32),(L 176906 510 1179).
    vm_compute;repeat constructor;discriminate. }
  apply Forall2_cons.
  { refine (conj eq_refl (conj eq_refl (conj eq_refl _))).
    exists (L 53470 510 1184),(L 282591 508 486),(L 176887 513 34),(L 176888 510 1182).
    vm_compute;repeat constructor;discriminate. }
  constructor.
Qed.
Lemma clears : Forall (fun r => match act (snd r) with Clear _ => True | _ => False end) (firstn 8 rows).
Proof. do 8 (apply Forall_cons;[exact I|]);constructor. Qed.
Local Opaque rows branches ExLoadOrder.stages operations.
Lemma included st q xs ps p :
  ExLoadLatest.latest st q xs ps = Some p ->
  exists x, In (x,p) (List.combine xs ps) /\ flag st (id (trigger x)) = true /\
    ExLoadMask.target st (selector p) = q.
Proof.
  revert ps. induction xs as [|x xs IH];intros [|a ps] E;try discriminate.
  cbn [ExLoadLatest.latest] in E. destruct (_ && _) eqn:T.
  - injection E as ->. apply andb_true_iff in T as [B C]. apply Z.eqb_eq in C. exists x. now repeat split;try left.
  - destruct (IH _ E) as [y [I R]]. exists y. split;[now right|exact R].
Qed.
Lemma pick_branch x p b :
  In (x,p) rows -> act p = Write b -> exists z, In z branches /\ wired (x,p) z.
Proof.
  intros I W. rewrite <- (firstn_skipn 8 rows) in I. apply in_app_iff in I as [I|I].
  - pose proof (proj1 (Forall_forall _ _) clears (x,p) I) as C. cbn [snd] in C. now rewrite W in C.
  - pose proof table as T. revert I. induction T as [|u v xs ys E R IH];[contradiction|].
    intros [->|N];[exists v;split;[now left|exact E]|].
    destruct (IH N) as [z [Z G]]. exists z. split;[now right|exact G].
Qed.
Definition sampled st (z:branch) :=
  ExLoadFinal.checked st (fst (fst z)) (snd (fst z)) /\ metadata st (snd (fst z)) (snd z).
Lemma zip st cs ss hs :
  Forall2 (ExLoadFinal.checked st) cs ss -> Forall2 (metadata st) ss hs ->
  Forall (sampled st) (List.combine (List.combine cs ss) hs).
Proof.
  intro C. revert hs. induction C;intros hs M;inversion M;subst;constructor;[split;assumption|auto].
Qed.
Lemma selected d st c x i f a b :
  observed d st -> gate x c i f a b -> flag st (id (trigger x)) = true ->
  flag st (id (ld c)) = true.
Proof.
  intros H (I & F & L & A & B & T) X.
  pose proof (logical _ _ H _ _ _ _ _ A (tap_bit _ _ H _ _ _ I) (tap_bit _ _ H _ _ _ L)) as D.
  pose proof (ArbKill.invert _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ F)) as E.
  pose proof (logical _ _ H _ _ _ _ _ T D E) as R.
  rewrite (ReadRoute.bit_value _ _ _ _ R),!andb_true_iff in X. tauto.
Qed.
End ExLoadOrigin.
