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
From Huma Require Import HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLine HumaDutWbRobMask
  HumaDutLoadAddress.
From Huma Require Import HumaDutWbRobStep HumaDutWbRobPending HumaDutWbRobRest HumaDutWbRobCapture HumaDutWbRobEdge HumaDutReclaim HumaDutCapture HumaDutRobDoneIndex HumaDutMatchFtqLogic.
From Huma Require Import HumaDutStqFastTypeQBFBits HumaDutWbRobReflect HumaDutResultCheck HumaDutStqFastTypeQPulse HumaDutStq HumaDutStqUpdate.
From Huma Require Import HumaDutStqFastTypeQBFCert HumaDutStqFastTypeQPeek HumaDutStqFastTypeQValid HumaDutStqFastTypeQBPayloadFault HumaDutStqArray HumaDutMemReadyQueue HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutStqFastTypeQBFRead .
From Huma Require Import HumaDutStqFastTypeQBFChain HumaDutWbRobKeep HumaDutMatchExtract HumaDutWbRobCommit HumaDutMatchPath.
Module StqFastTypeQBFRegister.
Import WbRob WbRobMask WbRobStep Select.
Local Notation net := (row_at cells).

Import WbRobRest WbRobKeep StqFastTypeQBFBits StqFastTypeQBFChain.
Definition fault st n:=flag st (RobIndex.phy_idx n+3).
Definition row n:=WbRobEdge.entry n.
Lemma capture start env snapshots j n :
 DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
 let st:=fst(snapshots j) in let after:=fst(snapshots (S j)) in
 flag st PhysicalGuard.running=true -> WbRobEdge.replaced st n=false ->
 fault after n=pf st (Next (last7 (row n))).
Proof.
 intros L B0 st after P Old.
 pose proof (WbRobEdge.physical n B0) as D. destruct D as (_ & _ & _ & B & W & Slice & A & F & M & R & N & C).
 destruct (StqFastTypeQBFCert.each _ B0) as [Loc [Wire _]].
 set (t:=WbRobEdge.entry n) in *. set (g:=StqFastTypeQBFCert.store_pf (WbRobPending.entry n)) in *.
  destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [X Y]]].
  destruct (Y _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (X _ _ _ Retire.reset_row) V).
  assert (Enabled : flag st PhysicalGuard.running = b).
  { destruct (Retire.reset_path _ _ b H I) as [_ Q]. fold st in Q.
    unfold flag,word. rewrite Q. destruct b;reflexivity. }

  assert (FF : Capture.ff 1 (tapped g 1) (ReadZero.t (gated t) 146 13)).
  { split;[reflexivity|]. split;[lia|]. split; [|exact Wire].
    split; [exact (width_of _ _ _ R)|cbn;lia]. }
  pose proof (Capture.capture e st after G U _ _ _ FF) as Cap.
  change (word after (id g) = bitSlice (word st (id (gated t))) 13 14) in Cap.
  pose proof (available _ B) as VB.
  pose proof (ArbBus.evaluate d st _ H VB) as GB. rewrite W in GB.
  pose proof (ArbBus.slice d st _ 12 7 _ H VB ltac:(lia) ltac:(lia)
    ltac:(rewrite W;lia) Slice) as Extract.
  change (bitSlice (ArbBus.val st (packed t)) 12 19 = word st (id (last7 t))) in Extract.
  pose proof (LoadLogic.mux d st H _ _ _ 146 _ _ _ _ _ _ M ltac:(lia)
    (tap_bit d st H _ _ _ A) (PhysicalPc.get d st H _ _ _ _ F) GB) as J.
  pose proof (masked_value d st H _ 146 _ b _ R ltac:(lia) (proj1 J) I (proj2 J)) as Q.
  rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ R))) in Q.

  rewrite P in Enabled. subst b. unfold fault, flag. rewrite <- Loc, Cap.
  unfold word at 1. rewrite Q. change (flag st (id (alloc t))=false) in Old.
  change ((bitSlice (if flag st (id (alloc t)) then word st (id (fresh t)) else ArbBus.val st (packed t)) 13 14=?1)
    = Z.testbit (word st (id (last7 t))) 1).
  rewrite Old, <- Extract, <- (Reclaim.extract _ 1 ltac:(lia)).
  f_equal. symmetry. exact (MatchExtract.nested (ArbBus.val st (packed t)) 12 7 1 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.
Definition memory st n:=exists i,(i<3)%nat /\ flag st (Stq.id (fst (Pulse.gate i n)))=true /\ StqFastTypeQBFRead.received st i=true.
Definition selected n i:=nth_error (suffix (row n)) (4+i).
Lemma port n i: (n<128)%nat -> (i<3)%nat -> exists u,selected n i=Some u /\
 id (change_en u)=Stq.id (fst (Pulse.gate i n)).
Proof.
 assert (T:forallb (fun n=>forallb (fun i=>match selected n i with
  | Some u=>id (change_en u)=?Stq.id (fst (Pulse.gate i n)) | _=>false end)
   (seq 0 3)) (seq 0 128)=true) by (vm_compute;reflexivity).
 intros N I. apply forallb_forall with (x:=n) in T;[|apply in_seq;lia].
 apply forallb_forall with (x:=i) in T;[|apply in_seq;lia].
 destruct (selected n i) as [u|];[exists u;split;[reflexivity|now apply Z.eqb_eq]|discriminate].
Qed.
Theorem step start env s j n :
 DutTrace.legal start env s (S j) -> (n<128)%nat ->
 let st:=fst(s j) in DutTrace.signal (env j) reset_n_id 1 1 ->
 WbRobEdge.replaced st n=false ->
 fault st n=true \/ memory st n -> fault (fst(s(S j))) n=true.
Proof.
 intros L N st P X A. pose proof (DutEdge.previous _ _ _ _ L) as T.
 rewrite (capture _ _ _ _ _ L N (WbRobCommit.running _ _ _ _ T P) X).
 destruct (Frame.at_edge _ _ _ _ T) as [d H].
 destruct (StqFastTypeQBFCert.each _ N) as [Loc [_ [Front Back]]].
 destruct (WbRobPending.physical _ N) as [[_ [C D]] R].
 destruct (WbRobEdge.physical _ N) as [U [B [Y _]]].
 apply (post _ _ _ _ _ T H O _ _ _ B Y Back).
 destruct A as [V|[i [I [Pulse0 F]]]].
 - left. rewrite <-U. unfold WbRobPending.endpoint.
   assert (W:incl (rev winners) winners) by (intros w M;now apply in_rev).
   rewrite (pre _ _ _ H n O (Start (init (WbRobPending.entry n))) _ _ N (conj C D) R W Front).
   unfold fault in V. rewrite <- Loc in V. exact V.
 - right. destruct (port _ _ N I) as [u [E Q0]]. exists (4+i)%nat,u.
   split;[exact E|]. rewrite Q0. split;[exact Pulse0|].
   do 3 (destruct i;[exact F|]);lia.
Qed.
End StqFastTypeQBFRegister.
