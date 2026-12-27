From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutCsrIrq HumaDutEdge.

From Huma Require Import HumaDutLoadDecode.

From Huma Require Import HumaDutBankPins.
Import BankPins.

Local Open Scope Z_scope.
From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutLdEnable.

From Huma Require Import HumaDutCsrNormalHistory.

From Huma Require Import HumaDutCsrNormalImmediate.

Local Open Scope Z_scope.

From Huma Require Import HumaDutPriority HumaDutChecker.
From Huma Require Import HumaDutCsrNormalSlotHistory.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathRs1.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathPrf HumaDutCsrNormalSlotGate HumaDutStqDataTag
 HumaDutStqDataForward.
Import Bus CsrNormalSlotHistory.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathSource HumaDutCsrPathCommit HumaDutCsrNormalMisaLink.
Import CsrPathSource.
From Huma Require Import HumaDutCsrPathPacket HumaDutCsrNormalBank HumaDutCsrNormalPins.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathRoute.
Import CsrPathRoute.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrPathBank HumaDutCsrPathWindow HumaDutCsrPathRequest
 HumaDutCsrPathHead HumaDutTransactions.

From Huma Require Import HumaDutCsrPathLink HumaDutCsrPathAllocation.
From Huma Require Import HumaDutCsrPathClassHistory HumaDutCsrPathSerialLive HumaDutCsrPathProgress.
From Huma Require Import HumaDutCsrPathHandoff HumaDutCsrPathRowCsr HumaDutCsrNormalHistory.
From Huma Require Import HumaDutCsrPathGroupDone HumaDutRobDonePhysical.
From Huma Require Import HumaDutCsrPathIqZeroRetire.
From Huma Require Import HumaDutCsrPathIqByAccount HumaDutCsrPathIqByRetire.
From Huma Require Import HumaDutCsrPathIqVersionCsr.
Module CsrPathBundle.
Import CsrPathRequest CsrPathLink.
Definition operands env s k old x :=
 write x=true -> candidate x=true -> covered (bitSlice x 20 32) ->
 ((4<=?LoadHistory.funct3 x)=false -> bitSlice x 15 20<>0 ->
    (CsrPathIqVersionCsr.provenance env s k old x \/
     CsrPathHandoff.accountable s (cycle s k) k old x \/
     let t:=fst(s (cycle s k)) in
     CsrPathPrf.skip t=false /\ StqDataForward.fast t (CsrPathPrf.tag t)=true /\
     CsrPathSource.coherent s (cycle s k) (CsrPathRs1.version old k O x))) /\
 (CsrNormalImmediate.command x<>1 -> CsrPathPacket.width s k).
Lemma source start env s k i :
 DutTrace.legal start env s (S k) -> let old:=fst (s k) in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false -> (i<8)%nat ->
 let x:=instruction s k old i in CsrPathAllocation.routed s k old i x ->
 complete s k old i x -> CsrPathSerialLive.clean s k old i -> sound s k old i x -> operands env s k old x -> policy s k old i x.
Proof.
 intros L old E Trap I x Routed D Clean Q U W T Addr. destruct (U W T Addr) as [B P]. split;[|exact P].
 intro G. destruct (D T W) as [K (h&Y&R)].
 pose proof (proj1 (CsrPathHead.event _ _ _ _ _ L I E K)) as Lane. subst i.
 destruct (Q K h (conj Y (or_intror R))) as (_&_&F).
 pose proof (DutEdge.previous _ _ _ _ L) as A.
 pose proof (CsrPathWindow.persist _ _ _ _ _ A Y (eq_trans (CsrPathLink.issue _ _ _ _ _ _ A Y F) W)) as V.
 destruct (Z.eq_dec (bitSlice x 15 20) 0) as [Zero|Nonzero].
 { exact (CsrPathIqZeroRetire.coherent _ _ _ _ _ L E K (proj2 (Routed K)) V Zero). }
 destruct (CsrPathWindow.latest _ _ _ _ A ltac:(pose proof (proj1 Y);lia) V) as [Last Issue].
 assert (B':CsrPathHandoff.accountable s (cycle s k) k old x \/ CsrPathSource.coherent s (cycle s k) (CsrPathRs1.version old k O x)).
 { destruct (B G Nonzero) as [New|[Base|(_&_&Fast)]];[|exact (or_introl Base)|exact (or_intror Fast)].
   left. pose proof (CsrPathIqVersionCsr.account _ _ _ _ x A (proj1 (proj2 E)) Last (Clean K V) Nonzero E New) as Ver.
   refine (CsrPathIqByAccount.resolve _ _ _ _ _ _ _ A _ Ver).
   exact (CsrPathIqByRetire.read _ _ _ _ _ _ L E Trap K (conj Last (or_introl (conj eq_refl Issue))) T (proj2 (Routed K))). }
 destruct B' as [B'|B'];[|exact B'].
 set (u:=CsrNormalHistory.last s k) in *.
 pose proof (proj1 (CsrPathRowCsr.launched _ _ _ _ _ A Last)) as J.
 destruct Last as (Ub&Run&Keep).
 pose proof (StqDataTag.prefix _ _ _ _ u A ltac:(lia)) as L0.
 destruct (Frame.at_edge _ _ _ _ L0) as [d H].
 pose proof (CsrNormalSlotGate.live _ _ H Run) as Z.
 refine (CsrPathHandoff.coherent _ _ _ _ _ _ _ A _ _ B').
 - change (0<last_load s u<Nat.pred k)%nat. lia.
 - intros q Iq. change (last_load s u<=q<k)%nat in Iq.
   destruct (Nat.lt_ge_cases q u).
   + exact (proj2 (proj2 (CsrPathSerialLive.recent _ _ _ _ L0 Z q ltac:(lia)))).
   + specialize (Keep q ltac:(lia)). apply andb_true_iff in Keep. exact (proj1 Keep).
Qed.
(* A correct ROB owner supplies the execution witness. The direct
   observation remains usable during recovery or simultaneous completions. *)
Definition progress env s k old i x :=
 if candidate x && write x then
   CsrPathGroupDone.contract env s k (RobPhysical.index old i) \/ CsrPathProgress.fired env s k
 else CsrPathProgress.safe s k old i.
Lemma delivery init env s k i :
 DutTrace.legal init env s (S k) -> let old:=fst (s k) in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false ->
 let x:=instruction s k old i in progress env s k old i x -> CsrPathProgress.progress env s k old i x.
Proof.
 intros L old E N x. unfold progress,CsrPathProgress.progress.
 destruct (candidate x && write x) eqn:W;[|trivial].
 apply andb_true_iff in W as [C _]. intros [A|A];[exact (CsrPathGroupDone.fires _ _ _ _ _ L E N C A)|exact A].
Qed.
(* The same physical route is used for all affected CSR addresses. *)
Definition consistent env s k old st i :=
 let x:=instruction s k old i in
 if LdEnable.trap old then
   LoadDecode.accepted st=true -> legal old x=true -> write x=false
 else progress env s k old i x /\ operands env s k old x.
Lemma ready start env s k :
 DutTrace.legal start env s (S k) ->
 let old:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
 Priority.event (env k) (env (S k)) old i -> CsrIrq.arbitration old st ->
 (CsrIrq.taken old=false -> PhysicalChecker.matching old st i) ->
 consistent env s k old st i -> CsrPathRoute.ready s k old st i.
Proof.
 intros L old st i E C M X. apply (CsrPathLink.ready _ _ _ _ L E C M).
 unfold CsrPathLink.consistent. fold old st i.
 unfold consistent in X. destruct (LdEnable.trap old) eqn:N;[exact X|].
 destruct X as [P Z]. destruct (CsrPathProgress.replay _ _ _ _ _ L E N (delivery _ _ _ _ _ L E N P)) as [D Y].
 pose proof (CsrPathClassHistory.routed _ _ _ _ _ L E (CsrPathSerialLive.issue _ _ _ _ _ L E Y)) as R.
 pose proof (CsrPathAllocation.sound _ _ _ _ _ L E N R) as Q.
 exact (conj D (conj Q (source _ _ _ _ _ L E N (proj1 (Slots.on_trace _ _ _ _ L)) R D Y Q Z))).
Qed.
Definition allowed env s k old st i:=
 consistent env s k old st i /\
 (grant old i=true -> CsrPathBank.epc old (word old 235494)).
Definition requirement (env:nat->State) s k old st i n f :=
 if Nat.eq_dec n 37 then consistent env s k old st i /\ CsrPathCommit.required env s k i
 else match BankPins.lookup n with
 | Some c =>
   if CsrNormalBank.shared n then consistent env s k old st i
   else (Transactions.possible st i \/ Transactions.drives_csr old st i=true) ->
     CsrNormalMisaLink.bank s k old st i n c
 | None =>
   match CsrNormalPins.lookup n,LdEnable.trap old with
   | Some _,false => allowed env s k old st i
   | _,_ => CsrNormalMisaLink.requirement s k (env k) old st i n f
   end
 end.
Theorem reduce start env s k :
 DutTrace.legal start env s (S k) ->
 let old:=fst (s k) in let st:=fst (s (S k)) in let i:=Slots.slot (env (S k)) in
 Priority.event (env k) (env (S k)) old i -> CsrIrq.arbitration old st ->
 (CsrIrq.taken old=false -> PhysicalChecker.matching old st i) ->
 forall n f, requirement env s k old st i n f -> CsrPathBank.previous env s k old st i n f.

Proof.
 intros L old st i E C M n f R. apply (CsrPathBank.reduce _ _ _ _ L E C M n f).
 fold old st i. pose proof (ready _ _ _ _ L E C M) as U. fold old st i in U.
 unfold requirement in R. unfold CsrPathBank.requirement.
 destruct (Nat.eq_dec n 37);[exact (conj (U (proj1 R)) (proj2 R))|].
 destruct (BankPins.lookup n) as [c|].
 - destruct (CsrNormalBank.shared n);[exact (U R)|exact R].
 - destruct (CsrNormalPins.lookup n) as [c|];[|exact R].
   destruct (LdEnable.trap old);[exact R|exact (conj (U (proj1 R)) (proj2 R))].
Qed.
End CsrPathBundle.
