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
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
From Huma Require Import HumaDivStep HumaDutExDivSign HumaDutStqWrite.
From Huma Require Import HumaDutExDivStep.
From Huma Require Import HumaDutExDivClock.
From Huma Require Import HumaDutExDivLoad.
From Huma Require Import HumaDutExDivTag.
From Huma Require Import HumaDutExDivPayload.
From Huma Require Import HumaDutExDivTrans HumaDutExDivWin HumaDutExDivBus HumaDutExDivRoute
 HumaDutArbResults.
From Huma Require Import HumaDutExDivTrace HumaDutExDivMode HumaDutExDivFinal HumaDutNpcDeepLdIqLong HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineDivideLog HumaDutPipelineDivideFeed HumaDutNpcDeepLdIqFeed
 HumaDutStqFastTypeQBHeldMaskPort HumaDutStqFastTypeQBHeldBefore HumaDutGprIqLayout HumaDutStatusBits.
Module PipelineDivideDrive.
Import ExDiv ExDivTrace ExDivTrans NpcDeepLdIqFeed.
Definition model f x y := DC.Req x y (negb (StqWrite.cut f 0 1=?1)) (StqWrite.cut f 1 1=?1) (0,0,true).
Lemma trace0 init env s p q f a :
 DutTrace.legal init env s (S p) -> (0<q<p)%nat ->
 (forall v,(q<=v<p)%nat -> flag (fst(s v)) PhysicalGuard.running=true) ->
 NpcDeepLdIqLong.front s p 1 q ->
 let st:=fst(s q) in let wb:=fst(s p) in
 flag wb 56811=true ->
 StatusBits.field (packet st 1) 114 3=f ->
 StatusBits.field (packet st 1) 126 1=1 ->
 StatusBits.field (packet st 1) 158 7=a ->
 StatusBits.field (word wb 53210) 145 1=1 /\ StatusBits.field (word wb 53210) 146 7=a /\
 word wb 53440=DC.expected (model f (src1 st 1) (src2 st 1)).
Proof.
 intros L Q Run (j&J&[Fire [Hold _]]&A) st wb Done Fn En Tag.
 pose proof (WbRobRetained.prefix _ _ _ _ j L ltac:(lia)) as Lj.
 assert (R:rst env j=true) by exact (StqFastTypeQBHeldBefore.power _ _ _ _ Lj (Run j ltac:(lia))).
 destruct (PipelineDivideLog.result _ _ _ _ j ifc0 (or_introl eq_refl) L ltac:(lia) R A Done) as (T&V).
 destruct (PipelineDivideFeed.fields _ _ _ j q 1 Lj ltac:(lia) (or_introl eq_refl) Fire
    (fun v P=>proj1 (Hold v P)) (fun v P=>Run v ltac:(lia))) as ((D&X&Y&F&_) & _&_&_&_&E).
 set (mid:=fst(s j)) in *.
 change (word mid 236706=StatusBits.field (packet st 1) 158 7) in D.
 change (word mid 236726=src1 st 1) in X.
 change (word mid 236728=src2 st 1) in Y.
 change (word mid 236714=StatusBits.field (packet st 1) 114 3) in F.
 change (word mid 236705=StatusBits.field (packet st 1) 126 1) in E.
 pose proof (f_equal (@snd (Z*Z) bool) T) as W.
 pose proof (f_equal (fun z=>snd (fst z)) T) as G.
 change ((StatusBits.field (word wb 53210) 145 1=?1)=(word mid 236705=?1)) in W.
 change (StatusBits.field (word wb 53210) 146 7=word mid 236706) in G.
 rewrite E,En in W. rewrite D,Tag in G.
 change (word wb 53440=DC.expected (model (word mid 236714) (word mid 236726) (word mid 236728))) in V.
 rewrite F,Fn,X,Y in V. exact (conj (proj1 (Z.eqb_eq _ _) W) (conj G V)).
Qed.
Lemma trace1 init env s p q f a :
 DutTrace.legal init env s (S p) -> (0<q<p)%nat ->
 (forall v,(q<=v<p)%nat -> flag (fst(s v)) PhysicalGuard.running=true) ->
 NpcDeepLdIqLong.front s p 3 q ->
 let st:=fst(s q) in let wb:=fst(s p) in
 flag wb 56890=true ->
 StatusBits.field (packet st 3) 114 3=f ->
 StatusBits.field (packet st 3) 126 1=1 ->
 StatusBits.field (packet st 3) 158 7=a ->
 StatusBits.field (word wb 53226) 145 1=1 /\ StatusBits.field (word wb 53226) 146 7=a /\
 word wb 53447=DC.expected (model f (src1 st 3) (src2 st 3)).
Proof.
 intros L Q Run (j&J&[Fire [Hold _]]&A) st wb Done Fn En Tag.
 pose proof (WbRobRetained.prefix _ _ _ _ j L ltac:(lia)) as Lj.
 assert (R:rst env j=true) by exact (StqFastTypeQBHeldBefore.power _ _ _ _ Lj (Run j ltac:(lia))).
 destruct (PipelineDivideLog.result _ _ _ _ j ifc1 (or_intror eq_refl) L ltac:(lia) R A Done) as (T&V).
 destruct (PipelineDivideFeed.fields _ _ _ j q 3 Lj ltac:(lia) (or_intror eq_refl) Fire
    (fun v P=>proj1 (Hold v P)) (fun v P=>Run v ltac:(lia))) as ((D&X&Y&F&_) & _&_&_&_&E).
 set (mid:=fst(s j)) in *.
 change (word mid 236822=StatusBits.field (packet st 3) 158 7) in D.
 change (word mid 236842=src1 st 3) in X.
 change (word mid 236844=src2 st 3) in Y.
 change (word mid 236830=StatusBits.field (packet st 3) 114 3) in F.
 change (word mid 236821=StatusBits.field (packet st 3) 126 1) in E.
 pose proof (f_equal (@snd (Z*Z) bool) T) as W.
 pose proof (f_equal (fun z=>snd (fst z)) T) as G.
 change ((StatusBits.field (word wb 53226) 145 1=?1)=(word mid 236821=?1)) in W.
 change (StatusBits.field (word wb 53226) 146 7=word mid 236822) in G.
 rewrite E,En in W. rewrite D,Tag in G.
 change (word wb 53447=DC.expected (model (word mid 236830) (word mid 236842) (word mid 236844))) in V.
 rewrite F,Fn,X,Y in V. exact (conj (proj1 (Z.eqb_eq _ _) W) (conj G V)).
Qed.
End PipelineDivideDrive.
