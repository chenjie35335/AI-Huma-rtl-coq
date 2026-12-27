From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard
  HumaDutFrame HumaDutStore HumaDutBus HumaDutReadZero HumaDutPc HumaDutLoadCore HumaDutStq
  HumaDutStqWrite HumaDutEdge HumaDutExMulMask HumaDutWbRobMask HumaDutMatchFtqLogic
  HumaDutMatchFront HumaDutMatchDecodeBus HumaDutMatchPipeEdge
  HumaDutNpcDeepJalIbMux HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbArray
  HumaDutNpcDeepJalIbRead HumaDutNpcDeepJalIbLayout HumaDutNpcDeepJalIbBank
  HumaDutNpcDeepJalIbEdge HumaDutNpcDeepJalIbQueue.
Import ListNotations Frame NativeStore Bus ReadZero LoadLogic MatchFront.
Import NpcDeepJalIbTable NpcDeepJalIbSelected NpcDeepJalIbLayout NpcDeepJalIbEdge NpcDeepJalIbQueue.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Module PipelineIbFault.
(* The 43-bit packet interposes the instruction page fault between
   the instruction and its FTQ index. It occupies bit 10 in both mux arms. *)
Definition fault x := StqWrite.cut x 10 1.
Definition saved st i := regval st i 4 1.
Definition sent st i := fault (word st (NpcDeepJalIbSelected.port i)).

Lemma pins :
  (let f := WbRobMask.cache [858%nat] in
    forallb (fun i => ff f i 4 1 10) (seq 0 64)) = true.
Proof. vm_compute;reflexivity. Qed.

Lemma fields :
  forallb (fun i => NpcDeepJalIbArray.field_at (Z.of_nat i) 10 4 1) (seq 0 64) = true.
Proof. vm_compute;reflexivity. Qed.

Lemma fetched st q : 0<=q<64 ->
  fault (NpcDeepJalIbArray.item st q) = saved st (Z.to_nat q).
Proof.
  intro Q. pose proof (proj1 (forallb_forall _ _) fields (Z.to_nat q)
    (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as F.
  cbv beta in F. rewrite Z2Nat.id in F by lia.
  unfold saved,regval,base. rewrite Z2Nat.id,StqWrite.cut_zero by lia.
  exact (NpcDeepJalIbArray.field_value st q 10 4 1 1 Q F ltac:(lia) ltac:(lia)).
Qed.

Lemma hold st i : fault (ExMulMask.data st (stored i)) = saved st i.
Proof.
  unfold fault,stored,tap_at,saved,regval.
  cbn [ExMulMask.data ExMulMask.width pick offset key].
  repeat (rewrite StqWrite.cut_split by lia;
    repeat match goal with |- context [if ?x then _ else _] =>
      let v:=eval vm_compute in x in change x with v; cbn iota end).
  reflexivity.
Qed.

Lemma step init env s j i : DutTrace.legal init env s (S j) -> (i<64)%nat ->
  saved (cycle s (S j)) i =
    if writes (cycle s j) i then sent (cycle s j) i else saved (cycle s j) i.
Proof.
  intros L I. destruct (NpcDeepJalIbBank.connected _ I) as (D&E&A&V&_).
  pose proof (proj1 (forallb_forall _ _) pins i (proj2 (in_seq 64 0 i) ltac:(lia))) as F.
  pose proof (NpcDeepJalIbBank.bank i 4 1 10 ltac:(lia) ltac:(lia) ltac:(lia) D F) as K.
  destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
  assert (C:saved (cycle s (S j)) i = fault (word (cycle s j) (id (latch i)))).
  { exact (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ H U K ltac:(lia)). }
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [e P].
  pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ P _ _ _ _ _ _ _ _ _ _ D ltac:(lia)
    (tap_bit e (cycle s j) P _ _ _ E) (PhysicalPc.get _ _ P _ _ _ _ A)
    (ExMulMask.payload _ _ P _ V))) as M.
  rewrite C. unfold writes,cycle. rewrite M. destruct (flag _ _);[reflexivity|apply hold].
Qed.

Lemma history init env s j i h : DutTrace.legal init env s j -> (i<64)%nat ->
  NpcDeepJalIbQueue.last s j i=Some h -> saved (cycle s j) i=sent (cycle s h) i.
Proof.
  induction j as [|j IH];[discriminate|].
  intros L I. cbn [NpcDeepJalIbQueue.last]. rewrite (step _ _ _ _ _ L I).
  destruct (writes _ _).
  - intro X. now inversion X.
  - exact (IH (DutEdge.previous _ _ _ _ L) I).
Qed.

Lemma source_eq a b h q : @Some (nat*nat) (a,b)=Some (h,q) -> h=a /\ q=b.
Proof. intro E. inversion E. auto. Qed.

Theorem recovered init env s j i h q :
  DutTrace.legal init env s j -> (i<8)%nat ->
  NpcDeepJalIbQueue.origin s j i=Some (h,q) ->
  StqWrite.cut (Bus.word (fst (s j)) (MatchDecodeBus.queue_key i)) 10 1 =
  StqWrite.cut (Bus.word (fst (s h)) (NpcDeepJalIbSelected.port q)) 10 1.
Proof.
  intros L I. destruct (Stq.on_trace _ _ _ _ L) as [d [H R]].
  destruct (NpcDeepJalIbQueue.connected i I) as (T&A&B).
  destruct (NpcDeepJalIbRead.read _ _ H _ R I) as [Q Y].
  pose proof (factor _ _ (MatchDecodeBus.queue_key i) (port (64+i)%nat) (NpcDeepJalIbRead.source i)
    391 (825+i) (ReadZero.page (NpcDeepJalIbMux.top (route (64+i)%nat))) (idx (NpcDeepJalIbMux.top (route (64+i)%nat))) 109 (938+i) H T A B) as W.
  unfold NpcDeepJalIbQueue.origin,bypass,position,cycle. cbv zeta. rewrite W,Y.
  destruct (flag _ _).
  - intro E. destruct (source_eq _ _ _ _ E) as [-> ->]. reflexivity.
  - destruct (NpcDeepJalIbQueue.last _ _ _) eqn:M;[|discriminate].
    intro E. destruct (source_eq _ _ _ _ E) as [-> ->].
    exact (eq_trans (fetched _ _ Q) (history _ _ _ _ (Z.to_nat (NpcDeepJalIbRead.head (fst (s j)) i)) _ L ltac:(lia) M)).
Qed.
End PipelineIbFault.

