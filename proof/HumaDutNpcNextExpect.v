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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal.
Import SeqCompare.
From Huma Require Import HumaDutCsrIrq HumaDutLdStep.

From Huma Require Import HumaDutNpcNextCond HumaDutStq.
From Huma Require Import HumaDutPrfEdge.
From Huma Require Import HumaDutReadZero HumaDutRetire HumaDutInput.
From Huma Require Import HumaDutMatchDispatch.
Module NpcNextExpect.
Import ReadZero MatchDispatch.
Definition control x := ((x =? 4) || (x =? 1)) || (x =? 2).
Definition group x := Z.testbit x 1.
Record route := Route {
  kind:link; e4:link; e1:link; e2:link; e18:link;
  either:link; jump:link; store:link; set1:link; atomic:link; sc:link;
  lsb:link; partial:link; high:link; result:link }.
Definition full p w := Tap (id p) w None (ReadZero.page p) (idx p).
Definition eq5 a b c := drives a 1 (VExprBinOp VBinEq (op b) (RV.lit 5 c)).
Definition lor a b c := drives a 1 (VExprBinOp VBinLOr (op b) (op c)).
Definition low2 p := tap_expr 2 (t p 3 0).
Definition wired r q :=
  f21 r = full (kind q) 5 /\ f18 r = full (result q) 3 /\ atwidth (kind q) 5 /\
  eq5 (e4 q) (kind q) 4 /\ eq5 (e1 q) (kind q) 1 /\ eq5 (e2 q) (kind q) 2 /\
  eq5 (e18 q) (kind q) 18 /\ lor (either q) (e4 q) (e1 q) /\
  lor (jump q) (either q) (e2 q) /\ atwidth (store q) 1 /\
  lor (set1 q) (jump q) (store q) /\ atwidth (atomic q) 1 /\
  drives (sc q) 1 (la (op (e18 q)) (op (atomic q))) /\ atwidth (lsb q) 1 /\
  drives (partial q) 3 (VExprCond (op (set1 q)) (join 3 1 (RV.lit 2 1) (op (lsb q)))
    (join 3 1 (RV.lit 2 0) (op (lsb q)))) /\
  drives (high q) 3 (VExprCond (op (store q)) (join 3 2 (RV.lit 1 1) (low2 (partial q))) (op (partial q))) /\
  drives (result q) 3 (VExprCond (op (sc q)) (RV.lit 3 5) (op (high q))).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma bit3 r q : wired r q -> control (pick st 5 (f21 r)) = true ->
  group (pick st 3 (f18 r)) = true.
Proof.
  intros (X&Y&K&E4&E1&E2&E18&P&J&D&U&A&C&L&F&G&M) V.
  rewrite X in V. rewrite Y. change (control (word st (id (kind q))) = true) in V.
  pose proof (get _ _ H _ _ _ _ K) as Z0.
  pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 4 E4 ltac:(lia) Z0) as R4.
  pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 1 E1 ltac:(lia) Z0) as R1.
  pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 2 E2 ltac:(lia) Z0) as R2.
  pose proof (NpcNextCond.equal _ _ H _ _ _ _ 5 _ 18 E18 ltac:(lia) Z0) as R18.
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ P R4 R1) as B1.
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ J B1 R2) as B2.
  unfold control in V. rewrite V in B2.
  assert (W:(word st (id (kind q)) =? 18) = false) by (apply Z.eqb_neq;intro W;rewrite W in V;discriminate).
  rewrite W in R18.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C R18 (tap_bit _ _ H _ _ _ A)) as R.
  pose proof (tap_bit _ _ H _ _ _ D) as T.
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ U B2 T) as Q.
  pose proof (tap_bit _ _ H _ _ _ L) as O.
  set (x:=flag st (id (lsb q))) in *.
  set (s:=flag st (id (store q))) in *.
  assert (I:rd d st (id (partial q)) = value 3 (if x then 3 else 2)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ F).
    unfold ev,ReadZero.op,join,node,RV.resize,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in Q,O. rewrite Q,O. destruct x;reflexivity. }
  assert (N:rd d st (id (high q)) = value 3 (if s then if x then 7 else 6 else if x then 3 else 2)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ G).
    unfold ev,ReadZero.op,low2,tap_expr,ReadZero.t,join,node,RV.resize,RV.cast. cbn [evalExpr offset key].
    unfold PhysicalGuard.read in T. unfold rd in I. rewrite T,I. destruct x,s;reflexivity. }
  assert (Z1:rd d st (id (result q)) = value 3 (if s then if x then 7 else 6 else if x then 3 else 2)).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ M).
    unfold ev,ReadZero.op,node,RV.resize,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in R. unfold rd in N. rewrite R,N. destruct x,s;reflexivity. }
  rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ M))) in Z1.
  change (group (word st (id (result q))) = true).
  unfold word. rewrite Z1. destruct x,s;reflexivity.
Qed.
End Run.
Definition routes := [
  Route (L 235518 848 877) (L 219870 2 402) (L 219872 2 403) (L 219874 2 404) (L 219858 2 399) (L 219873 17 335) (L 219875 67 438) (L 219869 67 450) (L 223096 102 786) (L 219859 2 430) (L 219861 17 344) (L 276569 123 602) (L 276568 129 56) (L 276567 130 490) (L 276566 132 754);
  Route (L 235553 848 912) (L 219911 2 617) (L 219912 2 618) (L 219914 2 619) (L 219899 2 614) (L 219913 18 25) (L 219915 67 458) (L 219910 67 470) (L 223117 103 24) (L 219900 2 645) (L 219901 18 34) (L 276505 123 660) (L 276504 129 111) (L 276503 130 542) (L 276502 132 803);
  Route (L 235588 848 947) (L 219952 2 838) (L 219953 2 839) (L 219955 2 840) (L 219940 2 835) (L 219954 18 133) (L 219956 67 478) (L 219951 67 490) (L 223138 103 57) (L 219941 2 866) (L 219942 18 142) (L 276439 123 667) (L 276438 129 118) (L 276436 130 549) (L 276435 132 810);
  Route (L 235623 848 982) (L 219993 2 1065) (L 219994 2 1066) (L 219996 2 1067) (L 219981 2 1062) (L 219995 19 34) (L 219997 67 498) (L 219992 67 510) (L 223160 103 87) (L 219982 2 1093) (L 219983 19 43) (L 276381 123 674) (L 276380 129 125) (L 276379 130 556) (L 276378 132 814);
  Route (L 235658 848 1017) (L 220034 2 1298) (L 220035 2 1299) (L 220037 2 1300) (L 220022 2 1295) (L 220036 19 142) (L 220038 67 518) (L 220033 67 530) (L 223180 103 114) (L 220023 2 1326) (L 220024 19 151) (L 276320 123 681) (L 276319 129 132) (L 276318 130 560) (L 276317 132 818);
  Route (L 235693 848 1052) (L 220074 3 137) (L 220076 3 138) (L 220078 3 139) (L 220062 3 134) (L 220077 20 49) (L 220079 67 538) (L 220073 67 550) (L 223199 103 138) (L 220063 3 165) (L 220065 20 58) (L 276258 123 688) (L 276257 129 136) (L 276256 130 564) (L 276255 132 822);
  Route (L 235728 848 1087) (L 220115 3 382) (L 220116 3 383) (L 220119 3 384) (L 220103 3 379) (L 220117 20 157) (L 220120 67 558) (L 220114 67 570) (L 223220 103 159) (L 220104 3 410) (L 220105 20 166) (L 276210 123 692) (L 276209 129 140) (L 276208 130 568) (L 276207 132 826);
  Route (L 235763 848 1122) (L 220156 3 630) (L 220157 3 631) (L 220159 3 632) (L 220144 3 627) (L 220158 21 62) (L 220160 67 576) (L 220155 67 588) (L 223240 103 174) (L 220145 3 657) (L 220146 21 71) (L 276153 123 696) (L 276152 129 144) (L 276151 130 572) (L 276150 132 830)].
Lemma checked : Forall2 wired dispatch routes.
Proof. do 8 (apply Forall2_cons; [vm_compute;repeat constructor;discriminate|]). constructor. Qed.
Lemma lane d st r : observed d st -> In r dispatch ->
  control (pick st 5 (f21 r)) = true -> group (pick st 3 (f18 r)) = true.
Proof.
  intros H I. assert (V:exists q, wired r q).
  { revert I. generalize checked. generalize routes, dispatch.
    intros xs ys W. induction W;[contradiction|].
    intros [<-|I];[eauto|apply IHW;assumption]. }
  destruct V as [q Q]. exact (bit3 _ _ H _ _ Q).
Qed.
End NpcNextExpect.
