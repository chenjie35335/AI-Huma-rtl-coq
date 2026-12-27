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
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutPipelineLoadPaAccept HumaDutExLoadAgFinal.
From Huma Require Import HumaDutPipelineLoadAgRoute HumaDutPipelineLoadPfFinal HumaDutPipelineLoadExact
 HumaDutLdTrace HumaDutLoadAddress HumaDutLdEnable HumaDutExLoadFields HumaDutExLoadResolve.
Module PipelineLoadField.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Let n:=RobPhysical.index old i.
Definition address:=bitSlice (LdTrace.report old i) 38 70=LoadAddress.address st.
Lemma source k b:ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 ExLoadAgFinal.contract s j i (ExLoadResolve.pa (fst(s k)) b) (LoadHistory.key x).
Proof.
 intro Fin. pose proof Fin as Initial.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 { destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }
 rewrite Tag in Fin. destruct Fin as [T [W U]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) as Lk.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (NK:StqFastTypeQPlain.no_atomic s (S k)) by (intros t l H;apply NA;lia).
 destruct (PipelineLoadAgOwner.writer _ _ _ _ _ _ Lk NK W) as (h&m&a&l&Pa&Alloc&D).
 assert (A:WbRobNonzero.allocated_lane s j n h m).
 { destruct Alloc as [[T0 [Y No]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. destruct (le_lt_dec (S k) u) as [Gt|Lt];[|apply No;lia].
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ u P ltac:(lia))) as [d H].
   exact (PipelineLoadAgStay.kept _ _ _ H J (U u ltac:(lia))). }
 pose proof (GprLastOp.allocated _ _ _ _ n h m P J A NZ) as Y.
 change (GprOrigin.source s j i=WbRobOrdinary.packet s h m) in Y.
 pose proof (GprPositive.no_fault _ _ _ _ _ P B (StqFastTypeRetire.clean _ _ _ _ _ L B E
   Tr)) as Fault.
 pose proof A as A0. destruct A as [[Time _] [[M _] _]].
 pose proof (WbRobRetained.prefix _ _ _ _ h P ltac:(lia)) as Lh.
 unfold x in O. rewrite Y in O,Fault.
 pose proof (PipelineLoadAgSent.f3 _ _ _ _ _ Lh M O Fault) as Fn.
 destruct D as (_&_&_&_&_&VA&C).
 exists k,b,(S h),a. split;[exact Initial|]. split;[reflexivity|]. split;[exact Pa|].
 rewrite C, PipelineLoadAgRoute.f3 by exact (StqFastTypeStore.load_opcode _ K). fold i x. unfold x. rewrite Y. exact Fn.
Qed.
Theorem width : bitSlice (LdTrace.report old i) 0 6=LoadHistory.bits (LoadHistory.key x).
Proof.
 destruct (PipelineLoadPfFinal.by_opcode _ _ _ _ L E N Tr (StqFastTypeStore.load_opcode _ K)) as (k&b&Fin).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B. fold i in B.
 assert (J:(0<j)%nat) by (destruct Fin;lia).
 destruct (ExLoadFields.on_trace _ _ _ _ i P B) as [_ [W _]]. fold old in W.
 rewrite W. exact (proj2 (ExLoadAgFinal.retire _ _ _ _ _ _ _ P J B K (source k b Fin))).
Qed.
Theorem fields : PipelineLoadExact.fields env s j <-> address.
Proof.
 split;[intros [A _];exact A|intro A;exact (conj A width)].
Qed.
End Report.
End PipelineLoadField.
