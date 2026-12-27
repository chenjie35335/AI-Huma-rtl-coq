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
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutLdEnable.
Module PipelineLoadPfRetire.
Lemma read start env s j i:
 DutTrace.legal start env s j -> (0<j)%nat -> (i<8)%nat -> RobFlags.exceptions (fst(s j)) i=false ->
 PipelineLoadPfFold.clean (fst(s j)) (RobPhysical.index (fst(s j)) i).
Proof.
 intros L J I X. destruct j as [|j];[lia|]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (RobCursor.on_trace _ _ _ _ L) as V. set (st:=fst(s(S j))) in *.
 set (n:=RobPhysical.index st i).
 assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
 assert (A:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (B:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 unfold RobFlags.exceptions in X. rewrite !orb_false_iff in X.
 destruct X as [[[[_ X] Y] _] _].
 change ((StqWrite.cut (word st (Dest.row i)) 14 1=?1)=false) in X.
 change ((StqWrite.cut (word st (Dest.row i)) 13 1=?1)=false) in Y.
 rewrite (RobPhysical.read _ _ _ H V I) in X,Y.
 pose proof (eq_trans (eq_sym (f_equal (fun t=>t=?1) (SqNextFields.read d st H (n mod 8) (n/8) 14 (PipelineLoadPfEdge.key n true) 1 A B ltac:(reflexivity)))) X) as X1.
 pose proof (eq_trans (eq_sym (f_equal (fun t=>t=?1) (SqNextFields.read d st H (n mod 8) (n/8) 13 (PipelineLoadPfEdge.key n false) 1 A B ltac:(reflexivity)))) Y) as Y1.
 exact (f_equal2 (@Datatypes.pair bool bool) X1 Y1).
Qed.
Lemma powered st:ExLoadTimeline.reset st=false -> LoadLogic.flag st PhysicalGuard.running=true.
Proof. unfold ExLoadTimeline.reset. rewrite orb_false_iff,negb_false_iff. tauto. Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Let n:=RobPhysical.index old i.
Section Opcode.
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis Code:x mod 128=3.

Theorem by_opcode k b:
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 ExLoadLast.issued (fst(s k)) (Z.of_nat n) b /\
 PipelineLoadPfFold.all (fst(s k)) (WbRobRest.suffix (WbRobEdge.entry n)).
Proof.
 intros Fin.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof Code as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 { destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }
 rewrite Tag in Fin. destruct Fin as [T [W U]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) P ltac:(lia)) as Lk.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 assert (NK:StqFastTypeQPlain.no_atomic s (S k)) by (intros t l H;apply NA;lia).
 destruct (PipelineLoadAgOwner.writer _ _ _ _ _ _ Lk NK W) as (h&m&a&l&Pa&Alloc&D).
 split;[exact W|].
 assert (C:PipelineLoadPfFold.clean old n).
 { exact (read _ _ _ _ _ P ltac:(lia) B (StqFastTypeRetire.clean _ _ _ _ _ L B E
   Tr)). }
 assert (Later:forall r,(k<r<=j)%nat -> PipelineLoadPfFold.clean (fst(s r)) n -> PipelineLoadPfFold.clean (fst(s(S k))) n).
 { induction r as [|r IH];[lia|]. intros R G. destruct (Nat.eq_dec k r) as [->|Ne];[exact G|].
   pose proof (WbRobRetained.prefix _ _ _ _ (S r) P ltac:(lia)) as Lr.
   destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ Lr)) as [d H].
   pose proof (U r ltac:(lia)) as Q.
   exact (IH ltac:(lia) (proj1 (PipelineLoadPfEdge.step _ _ _ _ _ Lr J (powered _ (proj1 Q)) (PipelineLoadAgStay.kept _ _ _ H J Q) G))). }
 destruct Alloc as [[_ [_ R]] _]. destruct Pa as [_ [A [D1 _]]].
 exact (proj2 (PipelineLoadPfEdge.step _ _ _ _ _ Lk J (powered _ (proj1 W)) (R k ltac:(lia)) (Later j ltac:(lia) C))).
Qed.
End Opcode.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Theorem retired k b:
 ExLoadLast.final s j (ExLoadRetire.robno old i) k b ->
 ExLoadLast.issued (fst(s k)) (Z.of_nat n) b /\
 PipelineLoadPfFold.all (fst(s k)) (WbRobRest.suffix (WbRobEdge.entry n)).
Proof.
 exact (by_opcode (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) (StqFastTypeStore.load_opcode _ K) k b).
Qed.
End Report.
End PipelineLoadPfRetire.
