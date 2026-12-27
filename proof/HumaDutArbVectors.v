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
From Huma Require Import HumaDutArbBus HumaDutArbLatch HumaDutStqWrite.
Import ArbBus.
Module ArbVectors.
Definition tags := (Cat (Cat (Wire 7 (Tap 53201 193 (Some 146) 380 774))
  (Cat (Wire 7 (Tap 53210 193 (Some 146) 379 185))
  (Wire 7 (Tap 53218 193 (Some 146) 379 186))))
  (Cat (Cat (Cat (Wire 7 (Tap 53226 193 (Some 146) 379 187))
  (Wire 7 (Tap 53232 193 (Some 146) 378 5)))
  (Cat (Wire 7 (Tap 53237 193 (Some 146) 378 16))
  (Wire 7 (Tap 282585 7 None 503 316))))
  (Cat (Cat (Wire 7 (Tap 282559 7 None 503 177))
  (Wire 7 (Tap 282533 7 None 503 38)))
  (Cat (Wire 7 (Tap 282509 7 None 502 934))
  (Zero 56))))).
Lemma tags_valid : ArbBus.valid tags.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition values := (Cat (Cat (Cat (Wire 32 (Tap 53437 32 None 382 261))
  (Wire 32 (Tap 53440 32 None 380 779)))
  (Cat (Cat (Wire 32 (Tap 53444 32 None 381 36))
  (Wire 32 (Tap 53447 32 None 381 171)))
  (Cat (Wire 32 (Tap 53451 32 None 380 142))
  (Wire 32 (Tap 53454 32 None 380 143)))))
  (Cat (Cat (Cat (Wire 32 (Tap 282586 32 None 621 714))
  (Wire 32 (Tap 282560 32 None 621 715)))
  (Cat (Wire 32 (Tap 282534 32 None 621 716))
  (Wire 32 (Tap 282510 32 None 621 717))))
  (Cat (Cat (Wire 32 (Tap 95800 166 (Some 119) 417 187))
  (Wire 32 (Tap 95806 166 (Some 119) 451 192)))
  (Cat (Wire 32 (Tap 95812 166 (Some 119) 473 311))
  (Zero 160))))).
Lemma values_valid : ArbBus.valid values.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition permissions := (Cat (Cat (Wire 1 (Tap 35028 1 None 296 930))
  (Wire 1 (Tap 35019 1 None 296 929)))
  (Cat (Cat (Cat (Cat (Wire 1 (Tap 35011 1 None 296 928))
  (Wire 1 (Tap 35002 1 None 296 927)))
  (Cat (Wire 1 (Tap 34994 1 None 296 926))
  (Wire 1 (Tap 34986 1 None 484 134))))
  (Cat (Cat (Wire 1 (Tap 34977 1 None 458 365))
  (Wire 1 (Tap 34969 1 None 433 635)))
  (Cat (Wire 1 (Tap 34961 1 None 508 476))
  (Wire 1 (Tap 34952 1 None 508 480)))))
  (Cat (Cat (Cat (Wire 1 (Tap 34944 1 None 508 484))
  (Wire 1 (Tap 34936 1 None 508 524)))
  (Cat (Wire 1 (Tap 34927 1 None 386 178))
  (Wire 1 (Tap 34919 1 None 386 177))))
  (Cat (Cat (Wire 1 (Tap 34911 1 None 388 230))
  (Wire 1 (Tap 34902 1 None 388 229)))
  (Cat (Wire 1 (Tap 34894 1 None 388 228))
  (Wire 1 (Tap 34886 1 None 390 40))))))).
Lemma permissions_valid : ArbBus.valid permissions.
Proof. vm_compute;repeat constructor;discriminate. Qed.

Definition fields c :=
  let p := pos c in
  0<=p<18 /\ field permissions p 1 <> None /\
  field tags ((17-p)*7) 7 <> None /\ field values ((17-p)*32) 32 <> None.
Lemma checked : Forall fields ports.
Proof. do 18 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]);constructor. Qed.
Definition fetch st b i n :=
  if flag st PhysicalGuard.running then read st n (match field b i n with Some t => t | None => None end)
  else 0.
Definition tag st c := fetch st tags ((17-pos c)*7) 7.
Definition data st c := fetch st values ((17-pos c)*32) 32.
Definition permit st c := fetch st permissions (pos c) 1.
Definition hit st a c := (permit st c =? 1) && (tag st c =? a).
Definition term st a c := if hit st a c then data st c else 0.
Definition issue st a :=
  if existsb (hit st a) ports then Some (fold_right Z.lor 0 (map (term st a) ports)) else None.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis Reset:rd d st 2 = value 1 (Z.b2z (flag st PhysicalGuard.running)).
Lemma project k p q b i n :
  from_output k p q b -> valid b -> 0<=i -> 0<n -> i+n<=width b -> field b i n<>None ->
  StqWrite.cut (word st k) i n = fetch st b i n.
Proof.
  intros D V I N W F. unfold fetch.
  rewrite (driven _ _ _ _ _ _ _ H Reset V ltac:(lia) D).
  destruct (flag st PhysicalGuard.running).
  - destruct (field b i n) eqn:T;[exact (slice _ _ _ _ _ _ H V I N W T)|contradiction].
  - unfold StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
    rewrite Z.div_0_l,Z.mod_0_l by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma route a c : fields c ->
  ArbLatch.issued st a c = hit st a c /\ ArbLatch.term st a c = term st a c.
Proof.
  intros (B & P & T & V).
  assert (E:ArbLatch.issued st a c = hit st a c).
  { unfold ArbLatch.issued,hit,permit,tag.
    pose proof (project 307272 510 1183 permissions (pos c) 1 ltac:(vm_compute;reflexivity)
      permissions_valid ltac:(lia) ltac:(lia) ltac:(change (pos c+1<=18);lia) P) as M.
    pose proof (project 307250 504 192 tags ((17-pos c)*7) 7 ltac:(vm_compute;reflexivity)
      tags_valid ltac:(lia) ltac:(lia) ltac:(change ((17-pos c)*7+7<=126);lia) T) as Y.
    rewrite <- M,<- Y. reflexivity. }
  split;[exact E|]. unfold ArbLatch.term,term,data. rewrite E.
  rewrite <- (project 307238 623 91 values ((17-pos c)*32) 32 ltac:(vm_compute;reflexivity)
    values_valid ltac:(lia) ltac:(lia) ltac:(change ((17-pos c)*32+32<=576);lia) V). reflexivity.
Qed.
End Circuit.
Theorem pending start env snapshots j a :
  DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in ArbLatch.pending st a = issue st a.
Proof.
  intros L st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A B]]].
  destruct (B _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (A _ _ _ Retire.reset_row) V).
  assert (R : flag st PhysicalGuard.running = b).
  { destruct (Retire.reset_path _ _ b H I) as [_ T]. fold st in T.
    unfold flag,word. rewrite T. destruct b;reflexivity. }
  rewrite <- R in I.
  assert (M:map (ArbLatch.term st a) ports = map (term st a) ports).
  { apply map_ext_in. intros c X. exact (proj2 (route d st H I a c
      (proj1 (Forall_forall _ _) checked _ X))). }
  assert (D:existsb (ArbLatch.issued st a) ports = existsb (hit st a) ports).
  { clear M. pose proof checked as P. induction P as [|c cs T P IH];[reflexivity|].
    cbn [existsb]. rewrite (proj1 (route d st H I a c T)),IH;reflexivity. }
  unfold ArbLatch.pending,issue. rewrite M,D. reflexivity.
Qed.
End ArbVectors.
