From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
Module ResetPaths.
Import ExDivZero ResetZero Unique.
Record mux := Mux {ctl:Z; src:Z; pin:Z; pg:Z; ix:Z; width:Z}.
Definition ref (k:Z):RV.expr:=VExprId k.
Definition expr x := if ctl x=?2 then VExprCond (ref 2) (ref (src x)) (ref (pin x))
 else VExprCond (ref (ctl x)) (ref (pin x)) (ref (src x)).
Definition typed m k w:=match get m k with
 |Some (_,_,RV.Eqn _ z _ None _)=>z=?w
 |_=>false end.
Definition input_ok x:=match row_at inputs (Z.to_nat (pg x)) (Z.to_nat (ix x)) with
 |Some (RV.Eqn k w _ None _)=>(k=?pin x)&&(w=?width x)
 |_=>false end.
Definition shape m k x:=match get m k with
 |Some (_,_,RV.Eqn _ w false None y)=>(w=?width x)&&ExDivShape.same y (RV.resize w (expr x))
 |_=>false end.
Definition check m t k x:=
 (if ctl x=?2 then true else typed m (ctl x) 1 && marked t (ctl x)) &&
 typed m (src x) (width x) && marked t (src x) && input_ok x && shape m k x &&
 ((width x=?1)||(width x=?4)||(width x=?7)).
Definition instruction := (Z*option mux)%type.
Definition verify m t (i:instruction):= match snd i with
 | None=>test m t false false (fst i)
 | Some x=>check m t (fst i) x end.
Fixpoint walk m t xs:= match xs with
 | []=>true
 | i::ys=>verify m t i && walk m (mark t (fst i)) ys end.
Definition finish t (xs:list instruction):=fold_left (fun a i=>mark a (fst i)) xs t.
End ResetPaths.
