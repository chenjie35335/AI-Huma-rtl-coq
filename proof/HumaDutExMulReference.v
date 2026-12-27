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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExMulExecute HumaDutStatusBits.
From Huma Require HumaMul HumaMulReference HumaCsrChecker.
Require Import RiscvTrans_Circuit.
Module ExMulReference.
Import StatusBits.
#[local] Existing Instance HumaCsrChecker.vids.
#[local] Existing Instance HumaCsrChecker.vops.
Section Reference.
Context (decls:Decls) (fs:Funcs) (pos:hpath) (iw:IFW) (updates:NW).
Let rd := wfind decls pos iw updates.
Let ev := evalExpr decls fs pos iw updates.
Hypothesis settled : forall b n x e,
  In b [items_194;items_196;items_197] ->
  HumaCsrChecker.item_at n b = Some (HumaCsrChecker.net x e) -> rd x = ev e.
Definition operands a b :=
  rd w_candidate_9 = HumaCsrChecker.bv 32 a /\ rd w__GEN_616 = HumaCsrChecker.bv 32 b /\
  rd w__T_193 = HumaCsrChecker.bv 32 a /\ rd w__T_194 = HumaCsrChecker.bv 32 b.
Lemma agrees a b c x : 0<=a<2^32 -> 0<=b<2^32 -> operands a b ->
  x = HumaMul.expected c a b ->
  HumaMulReference.selected decls fs pos iw updates c = HumaCsrChecker.bv 32 x.
Proof.
  intros A B (P & Q & R & S) ->.
  exact (HumaMulReference.reference_result _ _ _ _ _ settled a b A B P Q R S c).
Qed.
Theorem trace0 start env snapshots j c :
  DutTrace.legal start env snapshots (S (S j)) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  flag st 52775 = true -> field (word st 16304) 0 5 = 14 ->
  field (word st 16304) 114 3 = HumaMul.code c -> field (word st 16304) 117 1 = 0 ->
  word mid 236944 = 0 -> flag mid 89879 = false -> flag mid 236994 = false ->
  flag after 53563 = false -> operands (word st 333944) (word st 332044) ->
  HumaMulReference.selected decls fs pos iw updates c = HumaCsrChecker.bv 32 (word after 53437).
Proof.
  intros L R R1 st mid after I U F W V M N A O.
  destruct (ExMulExecute.trace0 _ _ _ _ c L R R1 I U F W V M N A) as [_ [P _]].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ (DutEdge.previous _ _ _ _ L))) as [d H].
  exact (agrees _ _ c _ (proj1 (PhysicalPc.get _ _ H 333944 32 650 789 ltac:(vm_compute;auto)))
    (proj1 (PhysicalPc.get _ _ H 332044 32 650 807 ltac:(vm_compute;auto))) O P).
Qed.
Theorem trace2 start env snapshots j c :
  DutTrace.legal start env snapshots (S (S j)) ->
  DutTrace.signal (env j) reset_n_id 1 1 -> DutTrace.signal (env (S j)) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let mid := fst (snapshots (S j)) in let after := fst (snapshots (S (S j))) in
  flag st 52847 = true -> field (word st 16623) 0 5 = 14 ->
  field (word st 16623) 114 3 = HumaMul.code c -> field (word st 16623) 117 1 = 0 ->
  word mid 236957 = 0 -> flag mid 89879 = false -> flag mid 236994 = false ->
  flag after 53563 = false -> operands (word st 333694) (word st 331898) ->
  HumaMulReference.selected decls fs pos iw updates c = HumaCsrChecker.bv 32 (word after 53444).
Proof.
  intros L R R1 st mid after I U F W V M N A O.
  destruct (ExMulExecute.trace2 _ _ _ _ c L R R1 I U F W V M N A) as [_ [P _]].
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ (DutEdge.previous _ _ _ _ L))) as [d H].
  exact (agrees _ _ c _ (proj1 (PhysicalPc.get _ _ H 333694 32 650 791 ltac:(vm_compute;auto)))
    (proj1 (PhysicalPc.get _ _ H 331898 32 650 809 ltac:(vm_compute;auto))) O P).
Qed.
End Reference.
End ExMulReference.
