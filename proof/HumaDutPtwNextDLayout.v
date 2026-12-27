From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextValid HumaDutPtwNextKeep HumaDutPtwNextAligned.
From Huma Require Import HumaDutPtwNextCache.
Import PtwCache.
From Huma Require Import HumaDutPtwNextWays HumaDutPtwNextDArray HumaDutPtwNextDMask
  HumaDutCapture HumaDutArbBus HumaDutStqWrite.
Import PtwDArray.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Module PtwDLayout.
Definition ways := map Z.of_nat (seq 0 64).
Definition bank q := nth (Z.to_nat q) [232700;232711;232722;232733;232744;232755;232760;232761;232762;232763;232701;232702;232703;232704;232705;232706;232707;232708;232709;232710;232712;232713;232714;232715;232716;232717;232718;232719;232720;232721;232723;232724;232725;232726;232727;232728;232729;232730;232731;232732;232734;232735;232736;232737;232738;232739;232740;232741;232742;232743;232745;232746;232747;232748;232749;232750;232751;232752;232753;232754;232756;232757;232758;232759] 0.
Definition read st q := word st (bank q).
Definition offset q := PtwDMask.start q.
Definition target q := port (bank q).
Definition source q := Tap 340966 8320 (Some (offset q)) 808 76.
Definition layout q :=
  0<=q<64 /\
  ArbBus.field entries (offset q) 130 = Some (Some (target q)) /\
  ArbBus.field fan (offset q) 130 = Some (Some (Tap 232809 130 None 846 843)) /\
  Capture.ff 130 (target q) (source q).
Fixpoint all xs :=
  match xs with []=>True | q::t=>layout q /\ all t end.
Local Definition eq_field (a b:option (option Bus.tap)) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Local Definition check f q :=
  let a:=target q in let t:=source q in
  (0 <=? q) && (q <? 64) &&
  (if eq_field (ArbBus.field entries (offset q) 130) (Some (Some a)) then true else false) &&
  (if eq_field (ArbBus.field fan (offset q) 130)
               (Some (Some (Tap 232809 130 None 846 843))) then true else false) &&
  (match Bus.offset a with None=>true | Some _=>false end) &&
  ResultCheck.atw_b f (Result.P 340966 808 76) 8320 &&
  (0 <=? offset q) && (offset q + Capture.len 130 t <=? 8320) &&
  (match f (Bus.page a) (Bus.index a) with
   | Some (RV.Eqn j u true None x) =>
       (j =? Bus.key a) && (u =? 130) &&
       ResultCheck.same x (RV.resize 130 (Capture.rhs 130 t))
   | _ => false end).
Local Lemma sound m q : check (ResultCheck.cache m) q=true -> layout q.
Proof.
  unfold check. rewrite !andb_true_iff,?Z.leb_le,?Z.ltb_lt.
  intros [[[[[[[[A B] C] D] E] F] G] H] I].
  destruct (eq_field _ _) as [J|];try discriminate.
  destruct (eq_field _ _) as [K|];try discriminate.
  refine (conj (conj A B) (conj J (conj K _))).
  unfold Capture.ff. split.
  - destruct (Bus.offset (target q));[discriminate|reflexivity].
  - split;[reflexivity|]. split.
    + exact (conj (ResultCheck.atw_ok _ _ _ F) (conj G (conj H (eq_refl : 8320 < 2^32)))).
    + rewrite ResultCheck.cache_ok in I.
      destruct (row_at cells _ _) as [[j u [] [b|] x]|];try discriminate.
      rewrite !andb_true_iff,!Z.eqb_eq in I. destruct I as [[-> ->] X].
      now rewrite (ResultCheck.sound _ _ X).
Qed.
Local Lemma batch m xs : forallb (check (ResultCheck.cache m)) xs=true -> all xs.
Proof.
  induction xs;cbn [forallb all];auto.
  rewrite andb_true_iff. intros [A B]. exact (conj (sound _ _ A) (IHxs B)).
Qed.
Lemma cert : all ways.
Proof.
  apply (batch (List.repeat false 808 ++ true :: List.repeat false 37 ++ [true])%list).
  vm_compute. reflexivity.
Qed.
Lemma member q : In q ways -> layout q.
Proof.
  assert (A:forall xs,all xs -> In q xs -> layout q).
  { induction xs as [|h t IH];intros C K;[contradiction|].
    destruct K as [<-|K];[exact (proj1 C)|exact (IH (proj2 C) K)]. }
  exact (A ways cert).
Qed.
End PtwDLayout.
