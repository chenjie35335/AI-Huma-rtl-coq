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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained
 HumaDutSqNextEntries HumaDutCapture
 HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutGprOriginCert HumaDutStqWrite.
From Huma Require Import HumaDutGprPermitPins HumaDutWbRobPending HumaDutWbRob HumaDutWbRobCapture HumaDutMatchExtract.
Import WbRobMask WbRobRest.
From Huma Require Import HumaDutStqFastTypePfCert HumaDutStqFastTypePfStep.
From Huma Require Import HumaDutPipelineLoadPfFold HumaDutPipelineLoadPfFlow HumaDutExLoadMux.
From Huma Require Import HumaDutPtwNextDrobCheck HumaDutResultCheck.
Module PipelineLoadPfEdge.
Import PipelineLoadPfFold.
Definition key n (slot:bool) := SqNextEntries.start (n mod 8) (n/8) + (if slot then 21 else 22).
Definition off (slot:bool):=if slot then 14 else 13.
Definition pin n slot :=
 let k:=key n slot in
 if k <? 257568 then L k 863 (Z.to_nat (k-256082))
 else if k <? 259059 then L k 864 (Z.to_nat (k-257568))
 else L k 865 (Z.to_nat (k-259059)).
Definition fragment t slot:= ReadZero.t (gated t) 146 (off slot).
Definition connections (f:lookup_fn) n t :=
 forall slot,let l:=pin n slot in
 f (ReadZero.page l) (idx l) = Some (RV.Eqn (id l) 1 true None
    (RV.resize 1 (tap_expr 1 (fragment t slot)))).
Definition valid f n t slot :=
 let p:=pin n slot in
 match f (ReadZero.page p) (idx p) with
 |Some (RV.Eqn i 1 true None rhs)=>(id p=?i)&&ResultCheck.same rhs (RV.resize 1 (tap_expr 1 (fragment t slot)))
 |_=>false end.
Lemma checked : let f:=PtwDrobCheck.cache cells [863;864;865]%nat in
 forallb (fun n=>let t:=WbRobEdge.entry n in valid f n t true && valid f n t false) (seq 0 128)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma at_n n : (n<128)%nat -> connections (row_at cells) n (WbRobEdge.entry n).
Proof.
 intros N slot. pose proof (proj1 (forallb_forall _ _) checked n ltac:(apply in_seq;lia)) as C.
 apply andb_prop in C as [A B].
 assert (D:valid (PtwDrobCheck.cache cells [863;864;865]%nat) n (WbRobEdge.entry n) slot=true) by (destruct slot;assumption).
 unfold valid in D. rewrite PtwDrobCheck.cache_ok in D.
 destruct (row_at cells _ _) as [[j w [] [x|] rhs]|] eqn:E;try discriminate;
 destruct w as [|[p|p|]|];try discriminate. apply andb_prop in D as [D G].
 apply Z.eqb_eq in D. subst j. rewrite (ResultCheck.sound _ _ G) in E. exact E.
Qed.
Lemma pin_id n slot : id (pin n slot) = key n slot.
Proof. unfold pin. repeat match goal with |- context [if ?b then _ else _] => destruct b end;reflexivity. Qed.
Lemma capture start env snapshots j n slot :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  flag st PhysicalGuard.running=true -> WbRobEdge.replaced st n=false ->
  word after (key n slot)=StqWrite.cut (word st (id (last7 (WbRobEdge.entry n)))) (off slot-12) 1.
Proof.
  intros L N st after On Skip.
  destruct (WbRobEdge.physical _ N) as (_ & _ & _ & B & W & D & S & F & M & R & _).
  pose proof (at_n n N slot) as C.
  set (t := WbRobEdge.entry n). fold t in B,W,S,F,M,R,D,C.
  destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [X Y]]].
  destruct (Y _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (X _ _ _ Retire.reset_row) V).
  assert (Enabled : flag st PhysicalGuard.running = b).
  { destruct (Retire.reset_path _ _ b H I) as [_ Q]. fold st in Q.
    unfold flag,word. rewrite Q. destruct b;reflexivity. }
  assert (FF : Capture.ff 1 (tapped (pin n slot) 1) (fragment t slot)).
  { split;[reflexivity|]. split;[lia|]. split; [|exact C].
    split; [exact (width_of _ _ _ R)|destruct slot;cbn;lia]. }
  pose proof (Capture.capture e st after G U _ _ _ FF) as Raw.
  assert (Cap : word after (id (pin n slot)) = StqWrite.cut (word st (id (gated t))) (off slot) 1) by (exact Raw).
  pose proof (available _ B) as VB.
  pose proof (ArbBus.evaluate d st _ H VB) as GB. rewrite W in GB.
  pose proof (ArbBus.slice d st _ 12 7 _ H VB ltac:(lia) ltac:(lia)
    ltac:(rewrite W;lia) D) as Extract.
  change (StqWrite.cut (ArbBus.val st (packed t)) 12 7 = word st (id (last7 t))) in Extract.
  pose proof (tap_bit d st H _ _ _ S) as Gate.

  pose proof (LoadLogic.mux d st H _ _ _ 146 _ _ _ _ _ _ M ltac:(lia)
    Gate (PhysicalPc.get d st H _ _ _ _ F) GB) as J.
  pose proof (masked_value d st H _ 146 _ b _ R ltac:(lia) (proj1 J) I (proj2 J)) as Q.
  rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ R))) in Q.
  rewrite Enabled in On. subst b. unfold WbRobEdge.replaced,WbRobCapture.reuse in Skip. fold t in Skip.
  rewrite <- pin_id,Cap. unfold word at 1. rewrite Q.
  change (StqWrite.cut (if flag st (id(alloc t)) then word st (id(fresh t)) else ArbBus.val st (packed t)) (off slot) 1= StqWrite.cut (word st (id(last7 t))) (off slot-12) 1).
  rewrite Skip,<-Extract. symmetry. destruct slot;[exact (MatchExtract.nested _ 12 7 2 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))|exact (MatchExtract.nested _ 12 7 1 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))].
Qed.
Theorem step start env s j n :
 DutTrace.legal start env s (S j) -> (n<128)%nat ->
 flag (fst(s j)) PhysicalGuard.running=true -> WbRobEdge.replaced (fst(s j)) n=false ->
 clean (fst(s(S j))) n ->
 clean (fst(s j)) n /\ all (fst(s j)) (suffix (WbRobEdge.entry n)).
Proof.
 intros L N On X C. destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as (d&H&R).
 apply (retained d _ H R _ N).
 unfold clean,flag in C. change ((word (fst(s(S j))) (key n true)=?1,word (fst(s(S j))) (key n false)=?1)=(false,false)) in C.
 rewrite (capture _ _ _ _ n true L N On X),(capture _ _ _ _ n false L N On X) in C. exact C.
Qed.
End PipelineLoadPfEdge.
