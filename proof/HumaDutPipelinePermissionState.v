From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutEdge HumaDutStq HumaDutStqWrite HumaDutStqStaResult
 HumaDutStqStaMode HumaDutPipeline HumaDutCsrPathMachineHeld HumaDutFrontContext HumaDutFrontCarry
 HumaDutNpcDeepLifeWindow HumaDutNpcDeepJalIbAgeGeneration HumaDutRobDoneHistory.
From Huma Require Import HumaDutPtwNextAccess.
Module PipelinePermissionState.
Definition context st := (PtwAccess.effective st false, Bus.word st 235490).
Import Bus StqStaMode.
Lemma next init env s j:
 DutTrace.legal init env s (S j) -> NpcDeepLifeWindow.running env s j ->
 context (fst(s(S j)))=context (fst(s j)).
Proof.
 intros L U. pose proof (FrontCarry.advance _ _ _ _ L U) as T.
 unfold FrontContext.context in T. injection T as X Y.
 pose proof (CsrPathMachineHeld.step _ _ _ _ CsrPathMachineHeld.MStatus L (proj1 U) (proj2 U)) as Z0.
 change (word (fst(s(S j))) 235490=word (fst(s j)) 235490) in Z0.
 change (word (fst(s(S j))) 235481=word (fst(s j)) 235481) in X.
 change (word (fst(s(S j))) 235493=word (fst(s j)) 235493) in Y.
 unfold context,PtwAccess.effective. now rewrite Y,Z0.
Qed.
Theorem stable init env s j a k n:
 DutTrace.legal init env s j -> RobHistory.continuous env s a j n ->
 (0<a /\ a<=k<=j)%nat -> context (fst(s k))=context (fst(s j)).
Proof.
 intros L R A. symmetry.
 refine (Pipeline.stable eq (@eq_refl _) (@eq_trans _) (DutTrace.legal init env s)
   (fun v=>context (fst(s v))) (NpcDeepLifeWindow.running env s)
   (DutEdge.previous _ _ _) (next init env s) k j L ltac:(lia) _).
 destruct a as [|a];[lia|]. intros v V.
 exact (NpcDeepJalIbAgeGeneration.running _ _ _ _ _ R v ltac:(lia)).
Qed.
End PipelinePermissionState.
