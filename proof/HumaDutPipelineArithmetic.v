From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs declsVModuleDecl.

From Huma Require Import HumaDutFrame HumaDutPriority HumaDutSlots HumaDutEdge
 HumaDutRobDonePhysical.
From Huma Require Import HumaDutArithmeticRoute HumaDutArithmetic.
From Huma Require Import HumaDutOrdinaryEntry HumaDutGprPositiveLookup HumaDutSequential.
From Huma Require Import HumaDutFaultPage HumaDutFetchValid HumaDutIrqWinner HumaDutBus.
From Huma Require Import HumaDutCsrIrq.
From Huma Require Import HumaDutSharedIssue.
From Huma Require Import HumaDutFrontTranslation.
From Huma Require Import HumaDutFrontRetired.
From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutCsrEvent HumaDutPipelineWidth.
From Huma Require Import HumaDutPipelineWriteback HumaDutCsrPathFreeRetire HumaDutCsrPathGpr
 HumaDutMoveRoute HumaDutPrf HumaDutGprPositive HumaDutRobFlags HumaDutStqFastTypeRetire
 HumaDutGprLastOp HumaDutRobDonePort HumaDutWbRobOrdinary HumaDutStqWrite.
From Huma Require Import HumaDutMoveFacts HumaDutMoveUpperFacts HumaDutStqFastTypeNormal
 HumaDutWbRobRetained HumaDutMoveUpperRaw.
From Huma Require Import HumaDutNpcDeepLdIqReplay HumaDutNpcDeepLdIqSupplied HumaDutPipelinePending HumaDutPipelineDispatch HumaDutPipelineCompletion HumaDutPipelineInteger HumaDutGprOpIq HumaDutWbRobNonzero.
From Huma Require Import HumaDutUpperExecution HumaDutNpcNextIndirect.
From Huma Require Import HumaDutExAlu HumaDutExLoadReplay HumaDutGprLastTrace.
From Huma Require Import HumaDutPipelineRegisterGrant HumaDutPipelineRegisterWindow.
From Huma Require Import HumaDutNpcDeepLdIqWakeWindow.
Module PipelineArithmetic.
Definition supply env s j i :=
 let x:=Sequential.fetch env s j i in
 bitSlice x 7 12<>0 ->
 match ArithmeticRoute.select x with
 | ArithmeticRoute.AddI =>
   if MoveRoute.marker s j i =? 1 then MoveRoute.needed env s j i x
   else PipelineWriteback.data s j i
     (fun st a=>UpperExecution.selected st a false (Bus.word (fst(s(S j))) 215200)
         (NpcNextIndirect.immediate x))
 | ArithmeticRoute.Reg _ =>
   ((PipelineDispatch.supplied s j i \/ PipelinePending.supplied s j i \/ NpcDeepLdIqSupplied.supplied s j i) \/ PipelineCompletion.supplied s j i \/ (Prf.preg (fst(s j)) i<>0 ->
     GprOpIq.dispatch (PipelineInteger.request (RobPhysical.index (fst(s j)) i)) s j i))
 | op => ArithmeticRoute.through (fun test=>PipelineWriteback.data s j i test)
            env s j i op
 end.
Definition final_data (s:nat->IFF) j i (u:Z) :=
 exists c, ExAlu.encoding u c /\
    (bitSlice u 7 12<>0 -> (Prf.preg (fst(s j)) i<>0 -> GprLastTrace.data s j i c) \/ NpcDeepLdIqReplay.supplied s j i \/
     NpcDeepLdIqWakeWindow.inputs s j i u).
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Let i:=Slots.slot (env (S j)).
Let old:=fst (s j).
Let st:=fst (s (S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Definition regular := Bus.word old 89879=0 /\ IrqWinner.admits old /\
 FrontTranslation.memory env s j /\ FetchValid.fault old i=false /\ GprPositiveLookup.encoding x.
Definition decoded := OrdinaryEntry.clear old st /\ GprPositiveLookup.encoding x.
Lemma decode : regular -> decoded.
Proof.
 intros (F&A&Mem&V&K).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.active _ _ _ _ L E (FrontRetired.history _ _ _ _ P N)) as R.
 destruct (FrontTranslation.reduce _ _ _ _ L (or_intror (conj (or_intror R) Mem))) as [_ W].
 pose proof (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F A)) as Y.
 split;[|exact K]. split;[exact F|]. split;[exact A|].
 unfold x,i in K. rewrite (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) in K.
 exact (proj2 (FaultPage.arithmetic _ _ _ _ L E W Y K) V).
Qed.
Lemma normal_clear : decoded -> Arithmetic.normal env s j i.
Proof.
 intros [[F [A Z0]] K].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (FrontRetired.history _ _ _ _ P N) as H.
 pose proof (FrontRetired.active _ _ _ _ L E H) as R.
 pose proof (FrontTranslation.known _ _ _ _ L (FrontRetired.initialized _ _ _ _ i P R)) as B.
 destruct (OrdinaryEntry.quiet _ _ _ _ L E F A) as [T Y].
 unfold x,i in K. rewrite (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) in K.
 exact (conj T (conj Y (conj Z0 (conj F (conj B (conj K
   (conj (proj1 (FrontRetired.reduce _ _ _ _ _ P R))
         (SharedIssue.consistent _ _ _ _ i P (or_intror H))))))))).
Qed.
Lemma normal : regular -> Arithmetic.normal env s j i.
Proof. intro C. exact (normal_clear (decode C)). Qed.
Lemma ordinary_clear : decoded -> bitSlice (Sequential.fetch env s j i) 7 12<>0 ->
 (ArithmeticRoute.select (Sequential.fetch env s j i)=ArithmeticRoute.AddI -> MoveRoute.marker s j i<>1) ->
 forall t m,WbRobNonzero.allocated_lane s j (RobPhysical.index old i) t m ->
 WbRobOrdinary.ordinary s t m.
Proof.
 intros C NZ M.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (normal_clear C)) as No.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_).
 assert (K:GprPositiveLookup.encoding x) by exact (proj2 C).
 unfold i in NZ. assert (Z:x<>0).
 { rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) in NZ.
   intro B. fold i x in NZ. rewrite B in NZ. apply NZ. reflexivity. }
 assert (U:GprOrigin.source s j i<>0) by (intro B;apply Z;unfold x;rewrite B;reflexivity).
 intros t m B.
   pose proof (GprLastOp.allocated _ _ _ _ _ _ _ P (proj1 (RobPort.coordinates _ _ V I)) B U) as H.
   change (GprOrigin.source s j i=WbRobOrdinary.packet s t m) in H.
   pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
   pose proof (Arithmetic.code _ K) as O.
   destruct O as [O|O];[exact (GprLastOp.ordinary _ _ _ _ _ _ _ L E B O)|].
   destruct B as [[T0 _] [[B0 _] _]].
   pose proof (WbRobRetained.prefix _ _ _ _ t P ltac:(lia)) as D.
   assert (Y:GprOriginMatch.insn (WbRobOrdinary.packet s t m)=x) by (rewrite <-H;reflexivity).
   assert (Fault:StqWrite.cut (WbRobOrdinary.packet s t m) 8 1=0).
   { rewrite <-H. exact (StqFastTypeNormal.clear _ _ _ _ _ L I E No). }
   unfold WbRobOrdinary.ordinary. destruct O as [O|O].
   + assert (R:MoveRoute.marker s j i<>1).
     { intro A. refine (M _ A).
       pose proof (proj2 (proj2 (MoveRoute.shape _ _ _ _ L E (normal_clear C)
          (eq_trans (f_equal (fun a=>a mod 128) (eq_sym W)) O) A))) as F.
       fold i in F. unfold ArithmeticRoute.select. rewrite (eq_trans (f_equal (fun a=>a mod 128) (eq_sym W)) O),F.
       reflexivity. }
     pose proof (proj1 (MoveFacts.sent_fields _ _ _ _ _ D B0
       (eq_trans (f_equal (fun a=>a mod 128) Y) O) Fault)) as Ty.
     change (StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=3) in Ty.
     rewrite Ty. split;[repeat split;reflexivity|]. rewrite <-H. unfold MoveRoute.marker in R.
     pose proof (bitSlice_bounds 132 133 (GprOrigin.source s j i)) as Q.
     change (0<=StqWrite.cut (GprOrigin.source s j i) 132 1<2) in Q. lia.
   + assert (Up:MoveUpperRaw.u (GprOriginMatch.insn (WbRobOrdinary.packet s t m) mod 128))
       by (rewrite Y;exact O).
     destruct (MoveUpperFacts.sent _ _ _ _ _ D B0 Up Fault) as [Ty Mark].
     change (StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=3) in Ty.
     rewrite Ty. split;[repeat split;reflexivity|exact Mark].
Qed.
Lemma ordinary : regular -> bitSlice (Sequential.fetch env s j i) 7 12<>0 ->
 (ArithmeticRoute.select (Sequential.fetch env s j i)=ArithmeticRoute.AddI -> MoveRoute.marker s j i<>1) ->
 forall t m,WbRobNonzero.allocated_lane s j (RobPhysical.index old i) t m ->
 WbRobOrdinary.ordinary s t m.
Proof. intro C. exact (ordinary_clear (decode C)). Qed.
Lemma allocated_clear : decoded -> bitSlice (Sequential.fetch env s j i) 7 12<>0 ->
 (ArithmeticRoute.select (Sequential.fetch env s j i)=ArithmeticRoute.AddI -> MoveRoute.marker s j i<>1) ->
 Prf.preg old i<>0.
Proof.
 intros C NZ M.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (normal_clear C)) as No.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_).
 assert (K:GprPositiveLookup.encoding x) by exact (proj2 C).
 unfold i in NZ. assert (Z:x<>0).
 { rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) in NZ.
   intro B. fold i x in NZ. rewrite B in NZ. apply NZ. reflexivity. }
 assert (U:GprOrigin.source s j i<>0) by (intro B;apply Z;unfold x;rewrite B;reflexivity).
 refine (CsrPathFreeRetire.nonzero _ _ _ _ _ L E _ _ (CsrPathSnapAllow.clean _ _ _ _ _ P (or_intror (StqFastTypeQNoA.plain _ _ _ _ P N)))).
 - pose proof (StqFastTypeRetire.clean _ _ _ _ _ L I E No) as F.
   pose proof (proj1 (orb_false_iff _ _) No) as R.
   rewrite <- (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) in NZ.
   assert (D:forall q,DutTrace.legal init env s q -> GprOrigin.source s q i<>0 ->
     GprPositiveLookup.encoding (GprOriginMatch.insn (GprOrigin.source s q i)) ->
     GprOrigin.destination (GprOrigin.source s q i) (RobFlags.exceptions (fst(s q)) i) (CsrIrq.taken (fst(s q))) =
     if RobFlags.exceptions (fst(s q)) i || CsrIrq.taken (fst(s q)) then 0
     else bitSlice (GprOriginMatch.insn (GprOrigin.source s q i)) 7 12).
   { intros [|q] Q X Y;[exfalso;apply X;reflexivity|].
     rewrite <- (GprOrigin.exact_destination _ _ _ _ _ Q I).
     exact (GprPositive.destination _ _ _ _ _ Q I (GprPositiveLookup.writes _ Y)). }
   rewrite (D _ P U K),F. assert (V0:forall (b:bool) (z:BinNums.Z), b=false -> z<>0 -> (if false || b then 0 else z)<>0).
   { intros b z ->. auto. }
   exact (V0 _ _ (proj1 R) NZ).
 - intros t m B. exact (proj2 (ordinary_clear C NZ M t m B)).
Qed.
Lemma allocated : regular -> bitSlice (Sequential.fetch env s j i) 7 12<>0 ->
 (ArithmeticRoute.select (Sequential.fetch env s j i)=ArithmeticRoute.AddI -> MoveRoute.marker s j i<>1) ->
 Prf.preg old i<>0.
Proof. intro C. exact (allocated_clear (decode C)). Qed.
Theorem replay_clear c :
 decoded -> ExAlu.encoding x c ->
 (bitSlice x 7 12<>0 -> GprLastTrace.data s j i c) -> Arithmetic.value_ok env s j i.
Proof.
 intros C Enc D NZ.
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 rewrite <-W in NZ. unfold Arithmetic.value_ok. rewrite <-W.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite (ExAlu.write _ _ _ _ _ H Enc).
 rewrite <- (ExLoadReplay.on_trace _ _ _ _ i (DutEdge.previous _ _ _ _ L)).
 exact (f_equal (@Some Z) (eq_sym (GprLastTrace.result_at _ _ _ _ _ _ L E
    (proj1 (proj1 (orb_false_iff _ _) (proj1 (normal_clear C)))) (D NZ)))).
Qed.
Theorem replay c :
 regular -> ExAlu.encoding x c ->
 (bitSlice x 7 12<>0 -> GprLastTrace.data s j i c) -> Arithmetic.value_ok env s j i.
Proof. intro C. exact (replay_clear c (decode C)). Qed.
Theorem selected c : ExAlu.encoding x c -> ArithmeticRoute.select x=ArithmeticRoute.Reg c.
Proof.
 intros [O [F G]]. unfold ArithmeticRoute.select. rewrite O,F,G. destruct c;reflexivity.
Qed.
Theorem readback_clear :
 decoded -> final_data s j i (Sequential.fetch env s j i) -> Arithmetic.value_ok env s j i.
Proof.
 intros C [c [Enc D]].
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
 rewrite <-W in Enc,D. apply (replay_clear c C Enc).
 intro NZ.
 assert (Tag:Prf.preg old i<>0).
 { apply (allocated_clear C);rewrite <-W;[exact NZ|rewrite (selected c Enc);discriminate]. }
 destruct (D NZ) as [V|V];[exact (V Tag)|].
 destruct V as [V|V].
 2:{ refine (NpcDeepLdIqReplay.from_issue _ _ _ _ _ _ L E N (proj1 (normal_clear C)) Enc NZ Tag _).
     exact (PipelineRegisterGrant.issued _ _ _ _ c L E N (normal_clear C) Enc
       (NpcDeepLdIqWakeWindow.reduce _ _ _ _ _ c L E N (proj1 (normal_clear C)) Enc V)). }
 exact (NpcDeepLdIqReplay.reduce _ _ _ _ _ _ L E N (proj1 (normal_clear C)) Enc NZ Tag V).
Qed.
Theorem readback :
 regular -> final_data s j i (Sequential.fetch env s j i) -> Arithmetic.value_ok env s j i.
Proof. intro C. exact (readback_clear (decode C)). Qed.
Theorem broadcast c :
 regular -> ExAlu.encoding x c ->
 (bitSlice x 7 12<>0 -> NpcDeepLdIqWakeWindow.inputs s j i x) ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros C Enc D n B.
 refine (Arithmetic.priority _ _ _ _ L E (normal C) n B _).
 intros _. refine (readback C _).
 pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W. rewrite <- W.
 exists c. split;[exact Enc|]. intros NZ. right. right. exact (D NZ).
Qed.
Theorem window c :
 regular -> ExAlu.encoding x c ->
 (bitSlice x 7 12<>0 -> PipelineRegisterWindow.inputs s j i x) ->
 forall n,(17<=n<=24 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros C Enc D. refine (broadcast c C Enc _).
 intro NZ. exact (NpcDeepLdIqWakeWindow.immediate _ _ _ _ (D NZ)).
Qed.
Theorem delivered : regular -> supply env s j i -> ArithmeticRoute.delivery env s j i.
Proof.
 intros C D Z. specialize (D Z).
 remember (ArithmeticRoute.select (Sequential.fetch env s j i)) as op eqn:Eq.
 assert (Apply:op<>ArithmeticRoute.AddI ->
   ArithmeticRoute.through (fun test=>PipelineWriteback.data s j i test)
   env s j i op -> ArithmeticRoute.needed env s j i op).
 { intros H Req. refine (ArithmeticRoute.lift _ _ _ _ _ _ _ Req).
   intros test G. exact (PipelineWriteback.reduce _ _ _ _ _ _ L E N
      (ordinary C Z ltac:(rewrite <- Eq;intros X;contradiction))
      (allocated C Z ltac:(rewrite <- Eq;intros X;contradiction)) G). }
 destruct op as [| |c|b c|b c|c| |].
 2: { change (MoveRoute.needed env s j i (Sequential.fetch env s j i)).
   destruct (MoveRoute.marker s j i =? 1) eqn:M;[exact D|].
   unfold MoveRoute.needed. rewrite M. apply Z.eqb_neq in M.
   exact (PipelineWriteback.reduce _ _ _ _ _ _ L E N
       (ordinary C Z (fun _=>M)) (allocated C Z (fun _=>M)) D). }
 5: { rename D into Q.
   destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_).
   pose proof (allocated C Z ltac:(rewrite <- Eq;discriminate)) as NZ.
   apply (PipelineInteger.reduce init env s j i (DutEdge.previous _ _ _ _ L)
     (proj1 (RobPort.coordinates _ _ V I))).
   destruct Q as [Q|[Q|Q]];[|exact (PipelineCompletion.reduce _ _ _ _ _ L E N NZ Q)|exact (Q NZ)].
   apply (PipelineCompletion.reduce _ _ _ _ _ L E N NZ).
   assert (Req:PipelineDispatch.supplied s j i).
   { destruct Q as [Q|Q];[exact Q|]. pose proof (DutEdge.previous _ _ _ _ L) as K.
     apply (PipelinePending.reduce _ _ _ _ _ K (StqFastTypeQNoA.plain _ _ _ _ K N)).
     destruct Q as [Q|Q];[exact Q|].
     pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
     pose proof (ArithmeticRoute.total x (proj2 (proj2 (proj2 (proj2 C))))) as T.
     rewrite W, <-Eq in T. rewrite <-W in T,Z.
     exact (NpcDeepLdIqSupplied.reduce _ _ _ _ _ _ L E N (proj1 (normal C)) T Z Q). }
   refine (PipelineDispatch.reduce _ _ _ _ _ L E N _ Req).
   pose proof (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) as W. fold i x in W.
   pose proof (ArithmeticRoute.total x (proj2 (proj2 (proj2 (proj2 C))))) as T.
   rewrite W, <-Eq in T. change (x mod 128=51). rewrite W. exact (proj1 T). }
 all: exact (Apply ltac:(discriminate) D).
Qed.
Theorem controls : regular -> forall n,(17<=n<=24 \/ 62<=n<=68)%nat -> PhysicalEvent.passes st n.
Proof.
 intros C n B. exact (Arithmetic.priority _ _ _ _ L E (normal C) n ltac:(lia) ltac:(lia)).
Qed.
Theorem result : regular ->
 (bitSlice x 7 12<>0 -> ArithmeticRoute.delivery env s j i \/ supply env s j i \/ Arithmetic.value_ok env s j i) ->
 forall n,(69<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof.
 intros C D n B. destruct (Z.eq_dec (bitSlice x 7 12) 0) as [Z0|Nz].
 - refine (Arithmetic.priority _ _ _ _ L E (normal C) n ltac:(lia) _).
   intros _ U. exfalso. apply U. unfold x,i in Z0.
   rewrite (proj2 (PipelineWidth.instruction _ _ _ _ L N E)) in Z0. exact Z0.
 - destruct (D Nz) as [R|[R|R]].
   + exact (ArithmeticRoute.priority _ _ _ _ L E (normal C) n ltac:(lia) (fun _=>R)).
   + exact (ArithmeticRoute.priority _ _ _ _ L E (normal C) n ltac:(lia) (fun _=>delivered C R)).
   + exact (Arithmetic.priority _ _ _ _ L E (normal C) n ltac:(lia) (fun _=>R)).
Qed.
End Step.
End PipelineArithmetic.
