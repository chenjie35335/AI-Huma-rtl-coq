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
From Huma Require Import HumaDutPtwNextValid.
From Huma Require HumaWalkPte HumaPtw HumaRead.
Import PtwValid HumaWalkChecker.
Module PtwObserved.
Definition pte z := bitSlice z 65 97.
Definition issued (snaps:nat->IFF) k z a b :=
  let u:=fst (snaps a) in let v:=fst (snaps b) in
  (0<a<=k)%nat /\ grant u=true /\ l1 u=true /\
  bitSlice z 129 130=1 /\
  bitSlice z 97 129=port_addr u /\
  port_addr u=(root u*1024+vpn u/1024)*4 /\
  bitSlice z 64 65=Z.b2z (dut_descend (pte z)) /\
  (dut_descend (pte z)=true ->
    (a<b<=k)%nat /\ grant v=true /\ l0 v=true /\
    bitSlice z 32 64=port_addr v /\
    port_addr v=(page_of (pte z)*1024+vpn v mod 1024)*4).

Lemma grants snaps k z : packet_origin snaps k z -> exists a b, issued snaps k z a b.
Proof.
  intro O. unfold packet_origin in O. set (st:=fst (snaps k)) in *.
  destruct O as [(V & A & X & B & Y & T) O]. unfold first_addr,first_data,last_addr in *.
  destruct (top st) eqn:Top.
  - destruct O as [D (a & I & G & L & _ & _ & E & Z0 & _)].
    exists a,a. unfold issued,pte. rewrite X,D,A,E. unfold bus_address in Z0.
    change (l1 (fst (snaps a))=true) in L. rewrite L in Z0. rewrite D in B.
    repeat split;try assumption;try lia;discriminate.
  - destruct O as [D (b & J & G0 & L0 & _ & E0 & P & Addr & _)].
    destruct P as (i & I & _ & _ & _ & _ & _ & a & H & G & L & _ & _ & E & Z0 & _).
    exists a,b. unfold issued,pte. rewrite X,D,A,E,Y,E0. unfold bus_address in Z0.
    change (l1 (fst (snaps a))=true) in L. rewrite L in Z0. rewrite D in B.
    repeat split;try assumption;try lia.
Qed.

(* The transport from the response bank through ROB/FTQ to the sampled
   checker, and association of grant context with the translation tag,
   are explicit premises. No address arithmetic is required of transport. *)
Definition delivered s p q z :=
  HumaRead.pin s (dut_ack p) = HumaRead.flag (bitSlice z 129 130 =? 1) /\
  HumaRead.pin s (dut_addr p) = HumaRead.bits 32 (bitSlice z 97 129) /\
  HumaRead.pin s (dut_ack q) = HumaRead.flag (bitSlice z 64 65 =? 1) /\
  HumaRead.pin s (dut_addr q) = HumaRead.bits 32 (bitSlice z 32 64).
Definition tagged (snaps:nat->IFF) a b z t :=
  raw_l1 t=pte z /\ witness_root t=root (fst (snaps a)) /\
  witness_vpn t/1024=vpn (fst (snaps a))/1024 /\
  (dut_descend (pte z)=true -> witness_vpn t mod 1024=vpn (fst (snaps b)) mod 1024).

Lemma observe snaps k z a b s p q t : issued snaps k z a b ->
  tagged snaps a b z t -> delivered s p q z -> HumaWalkPte.observed_trace s p q t.
Proof.
  intros (_ & _ & _ & V & A & Root & B & Child) (X & R & U & L) (C & D & E & F) Req.
  rewrite X. assert (T:0<=pte z<2^32) by (exact (bitSlice_bounds 65 97 z)).
  destruct (HumaPtw.pte_all_inputs (pte z) true T) as [snap [Cycle _]].
  destruct (HumaWalkPte.classifier_cycle _ _ T Cycle) as [P Q].
  exists snap,(dut_descend (pte z)),(page_of (pte z)).
  refine (conj T (conj Cycle (conj P (conj Q _)))).
  rewrite V in C. rewrite A,Root in D. rewrite B in E. rewrite R,U.
  split;[exact C|]. split;[exact D|]. split.
  - destruct (dut_descend (pte z));exact E.
  - intro G. destruct (Child G) as (_ & _ & _ & H & Y).
    rewrite H,Y in F. rewrite (L G). exact F.
Qed.

Theorem client_trace start env snaps j c :
  DutTrace.legal start env snaps (S j) -> (c=data_c \/ c=inst_c) ->
  let st:=fst (snaps (S j)) in let z:=record st (lane c) in
  ready st c=true ->
  exists k a b, (0<k<=j)%nat /\ authorized (fst (snaps k)) (lane c)=true /\
    issued snaps k z a b /\
    forall s p q t, tagged snaps a b z t -> delivered s p q z ->
      HumaWalkPte.observed_trace s p q t.
Proof.
  intros L C st z R.
  destruct (active _ _ _ _ _ L C R) as (k & K & A & O).
  destruct (grants _ _ _ O) as (a & b & G).
  exists k,a,b. refine (conj K (conj A (conj G _))).
  intros s p q t. exact (observe _ _ _ _ _ _ _ _ _ G).
Qed.
End PtwObserved.
