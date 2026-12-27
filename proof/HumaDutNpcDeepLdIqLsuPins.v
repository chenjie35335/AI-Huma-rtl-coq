From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadResponse
 HumaDutExLoadReplay HumaDutExLoadFinal.
From Huma Require Import HumaDutExLoadMeta HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadArray
 HumaDutStqFastTypeQBWakeBroadcast HumaDutNpcDeepLdIqLsuGate.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Module NpcDeepLdIqLsuPins.
Import ExLoadMux ExLoadPort StqFastTypeQBWakeBroadcast.
Record path:= Row {bank:ExLoadPort.port; s0:link; s1:link; s2:link; s3:link; s4:link; nofault:link; noKill:link; killed:link; overlap:link; mask:link; spec:link; prior:link; nz:link; other:link }.
Definition hold i:=nth (i-14)%nat [282591;282564;282537;282513] 0.
Definition wired i r c (e:ExLoadReplay.origin) :=
 let w:=outer (bank r) in let x:=ExLoadQueue.live_in (snd e) in
 id (NpcDeepLdIqLsuGate.defer c)=hold i /\
 ExLoadMeta.wired (bank r) /\ atwidth (addr (bank r)) 6 /\
 addr (bank r)=ExLoadQueue.first (snd e) /\ ExLoadResponse.is_load (fst(fst e))=true /\
 tag(lane i)=ReadZero.t w 185 138 /\ proper 1 (t w 185 68) /\ proper 32 (t w 185 145) /\
 atwidth x 1 /\ atwidth (spec r) 1 /\ atwidth (prior r) 1 /\ atwidth (nz r) 1 /\ atwidth (other r) 1 /\
 drives (ld c) 1 (VExprBinOp VBinLOr (op x) (op (other r))) /\
 drives (s0 r) 1 (la (op x) (op (spec r))) /\
 drives (s1 r) 1 (la (op (s0 r)) (op (prior r))) /\
 drives (s2 r) 1 (la (op (s1 r)) (op (nofault r))) /\
 drives (s3 r) 1 (la (op (s2 r)) (op (nz r))) /\
 drives (s4 r) 1 (la (op (s3 r)) (node 94423)) /\
 drives (nofault r) 1 (VExprUniOp VUniNot (tap_expr 1 (t w 185 68))) /\
 drives (mask r) 32 (VExprBinOp VBinBAnd (tap_expr 32 (t w 185 145)) (node 165934)) /\
 drives (overlap r) 1 (VExprUniOp VUniOr (op (mask r))) /\
 drives (killed r) 1 (la (node 236994) (op (overlap r))) /\
 drives (noKill r) 1 (VExprUniOp VUniNot (op (killed r))) /\
 drives (live (lane i)) 1 (la (op (s4 r)) (op (noKill r))).
Local Definition pin (r:link) := Result.P (id r) (ReadZero.page r) (idx r).
Local Definition drv f r := ResultCheck.drives_b f (pin r).
Local Definition wid f r := ResultCheck.atw_b f (pin r).
Local Lemma drv_ok ps r w e : drv (ResultCheck.cache ps) r w e=true -> drives r w e.
Proof. exact (ResultCheck.drives_ok ps (pin r) w e). Qed.
Local Lemma wid_ok ps r w : wid (ResultCheck.cache ps) r w=true -> atwidth r w.
Proof. exact (ResultCheck.atw_ok ps (pin r) w). Qed.
Local Definition pages : list Z := [12;47;48;49;50;95;96;104;105;108;109;114;119;122;295;296;298;855].
Local Definition plan := map (fun i=>existsb (Z.eqb (Z.of_nat i)) pages) (seq 0 856).
Local Definition test f i r c (e:ExLoadReplay.origin) :=
 let p:=bank r in let w:=outer p in let x:=ExLoadQueue.live_in (snd e) in
 drv f (index7 p) 7 (index_expr (id (addr p))) &&
 drv f (shifted p) 185 (ExLoadArray.port (id (index7 p))) &&
 drv f (inner p) 185 (VExprCond (op (allowed p)) (op (shifted p)) (op (fill1 p))) &&
 drv f (outer p) 185 (VExprCond (high (id (index7 p))) (op (inner p)) (op (fill2 p))) &&
 wid f (addr p) 6 && wid f w 185 && wid f x 1 && wid f (spec r) 1 &&
 wid f (prior r) 1 && wid f (nz r) 1 && wid f (other r) 1 &&
 drv f (ld c) 1 (VExprBinOp VBinLOr (op x) (op (other r))) &&
 drv f (s0 r) 1 (la (op x) (op (spec r))) &&
 drv f (s1 r) 1 (la (op (s0 r)) (op (prior r))) &&
 drv f (s2 r) 1 (la (op (s1 r)) (op (nofault r))) &&
 drv f (s3 r) 1 (la (op (s2 r)) (op (nz r))) &&
 drv f (s4 r) 1 (la (op (s3 r)) (node 94423)) &&
 drv f (nofault r) 1 (VExprUniOp VUniNot (tap_expr 1 (t w 185 68))) &&
 drv f (mask r) 32 (VExprBinOp VBinBAnd (tap_expr 32 (t w 185 145)) (node 165934)) &&
 drv f (overlap r) 1 (VExprUniOp VUniOr (op (mask r))) &&
 drv f (killed r) 1 (la (node 236994) (op (overlap r))) &&
 drv f (noKill r) 1 (VExprUniOp VUniNot (op (killed r))) &&
 drv f (live (lane i)) 1 (la (op (s4 r)) (op (noKill r))).
Local Lemma sound i r c e :
 (let p:=bank r in id (NpcDeepLdIqLsuGate.defer c)=hold i /\
 drives (allowed p) 1 (legal_index (id (index7 p))) /\ filler (fill1 p) /\ filler (fill2 p) /\
 addr p=ExLoadQueue.first (snd e) /\ ExLoadResponse.is_load (fst(fst e))=true /\
 tag(lane i)=ReadZero.t (outer p) 185 138) ->
 (let f:=ResultCheck.cache plan in test f i r c e)=true -> wired i r c e.
Proof.
 intros (D & A & B & C & E & F & G) T. unfold test in T.
 apply andb_prop in T as [T T23].
 apply andb_prop in T as [T T22].
 apply andb_prop in T as [T T21].
 apply andb_prop in T as [T T20].
 apply andb_prop in T as [T T19].
 apply andb_prop in T as [T T18].
 apply andb_prop in T as [T T17].
 apply andb_prop in T as [T T16].
 apply andb_prop in T as [T T15].
 apply andb_prop in T as [T T14].
 apply andb_prop in T as [T T13].
 apply andb_prop in T as [T T12].
 apply andb_prop in T as [T T11].
 apply andb_prop in T as [T T10].
 apply andb_prop in T as [T T9].
 apply andb_prop in T as [T T8].
 apply andb_prop in T as [T T7].
 apply andb_prop in T as [T T6].
 apply andb_prop in T as [T T5].
 apply andb_prop in T as [T T4].
 apply andb_prop in T as [T T3].
 apply andb_prop in T as [T T2].
 rename T into T1.
 apply drv_ok in T1.
 apply drv_ok in T2.
 apply drv_ok in T3.
 apply drv_ok in T4.
 apply wid_ok in T5.
 apply wid_ok in T6.
 apply wid_ok in T7.
 apply wid_ok in T8.
 apply wid_ok in T9.
 apply wid_ok in T10.
 apply wid_ok in T11.
 apply drv_ok in T12.
 apply drv_ok in T13.
 apply drv_ok in T14.
 apply drv_ok in T15.
 apply drv_ok in T16.
 apply drv_ok in T17.
 apply drv_ok in T18.
 apply drv_ok in T19.
 apply drv_ok in T20.
 apply drv_ok in T21.
 apply drv_ok in T22.
 apply drv_ok in T23.
 assert (P:proper 1 (t (outer (bank r)) 185 68)) by (split;[exact T6|simpl;lia]).
 assert (Q:proper 32 (t (outer (bank r)) 185 145)) by (split;[exact T6|simpl;lia]).
 exact (conj D (conj (conj T1 (conj A (conj T2 (conj T3 (conj T4 (conj B C)))))) (conj T5 (conj E (conj F (conj G (conj P (conj Q (conj T7 (conj T8 (conj T9 (conj T10 (conj T11 (conj T12 (conj T13 (conj T14 (conj T15 (conj T16 (conj T17 (conj T18 (conj T19 (conj T20 (conj T21 (conj T22 T23)))))))))))))))))))))))).
Qed.
Local Definition r14 := (Row (ExLoadPort.Port (L 245613 855 762) (L 95726 12 966) (L 95727 47 21) (L 95728 47 22) (L 95729 95 330) (L 95730 104 993) (L 362304 0 142) (L 362305 0 143))
(L 94371 105 289) (L 94374 114 1063) (L 94375 119 156) (L 94377 122 128) (L 94378 295 81) (L 95723 108 665) (L 94383 122 129) (L 94382 119 157) (L 94381 114 1064) (L 94380 108 663) (L 94370 12 1229) (L 94373 108 661) (L 94376 108 662) (L 282737 296 555)).
Local Definition r15 := (Row (ExLoadPort.Port (L 245614 855 763) (L 95744 12 1032) (L 95745 47 23) (L 95747 48 0) (L 95748 95 331) (L 95749 104 994) (L 362308 0 146) (L 362309 0 147))
(L 94386 105 356) (L 94389 114 1066) (L 94390 119 161) (L 94392 122 133) (L 94393 295 82) (L 95742 108 951) (L 94398 122 134) (L 94397 119 162) (L 94396 114 1067) (L 94395 108 949) (L 94385 12 1230) (L 94388 108 947) (L 94391 108 948) (L 282718 296 556)).
Local Definition r16 := (Row (ExLoadPort.Port (L 245615 855 764) (L 95762 12 1098) (L 95763 48 1) (L 95764 49 0) (L 95765 95 332) (L 95766 104 995) (L 362312 0 150) (L 362313 0 151))
(L 94401 105 422) (L 94404 114 1069) (L 94405 119 163) (L 94407 122 135) (L 94408 295 83) (L 95760 109 156) (L 94413 122 136) (L 94412 119 164) (L 94411 114 1070) (L 94410 109 154) (L 94400 12 1231) (L 94403 109 152) (L 94406 109 153) (L 282701 296 557)).
Local Definition r17 := (Row (ExLoadPort.Port (L 245616 855 765) (L 95781 12 1164) (L 95782 49 1) (L 95783 50 0) (L 95784 95 333) (L 95785 104 996) (L 362316 0 154) (L 362317 0 155))
(L 94416 105 488) (L 94419 114 1072) (L 94420 119 165) (L 94422 122 137) (L 94425 295 84) (L 95779 109 441) (L 94429 122 138) (L 94428 119 166) (L 94427 114 1073) (L 94426 109 439) (L 94415 12 1232) (L 94418 109 437) (L 94421 109 438) (L 282682 296 558)).
Local Definition check f i r j :=
 match nth_error (List.combine ExLoadPaths.channels ExLoadFinal.sources) j with
 | Some (c,e) => test f i r c e | None => false end.
Local Lemma cert : (let f:=ResultCheck.cache plan in
 check f 14 r14 3 &&
 check f 15 r15 2 &&
 check f 16 r16 1 &&
 check f 17 r17 0)=true.
Proof. vm_compute; reflexivity. Qed.
Local Definition rest r i j :=
 match nth_error (List.combine ExLoadPaths.channels ExLoadFinal.sources) j with
 | Some (c,e) => (let p:=bank r in id (NpcDeepLdIqLsuGate.defer c)=hold i /\
 drives (allowed p) 1 (legal_index (id (index7 p))) /\ filler (fill1 p) /\ filler (fill2 p) /\
 addr p=ExLoadQueue.first (snd e) /\ ExLoadResponse.is_load (fst(fst e))=true /\
 tag(lane i)=ReadZero.t (outer p) 185 138)
 | None => False end.
Local Lemma resolve r i j : rest r i j -> check (ResultCheck.cache plan) i r j=true ->
 exists r c e, In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) /\ wired i r c e.
Proof.
 unfold rest,check. destruct (nth_error _ j) as [[c e]|] eqn:M; [|contradiction].
 intros P Q. exists r,c,e. split;[exact (nth_error_In _ _ M)|exact (sound _ _ _ _ P Q)].
Qed.
Lemma elements i:(14<=i<18)%nat -> exists r c e,
 In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) /\ wired i r c e.
Proof.
 intros I. pose proof cert as T. apply andb_prop in T as [T T17]. apply andb_prop in T as [T T16]. apply andb_prop in T as [T14 T15]. assert (T:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct T as [->|[->|[->| ->]]].
 - apply (resolve r14 _ 3);[vm_compute;repeat constructor;discriminate|exact T14].
 - apply (resolve r15 _ 2);[vm_compute;repeat constructor;discriminate|exact T15].
 - apply (resolve r16 _ 1);[vm_compute;repeat constructor;discriminate|exact T16].
 - apply (resolve r17 _ 0);[vm_compute;repeat constructor;discriminate|exact T17].
Qed.
End NpcDeepLdIqLsuPins.
