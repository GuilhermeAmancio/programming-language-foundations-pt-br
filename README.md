# programming-language-foundations-pt-br
Projeto de tradução para o português de Programming Language Foundations.

Tradução não oficial para o português brasileiro do livro **Programming Language Foundations** (*Software Foundations*, Volume 2), originalmente escrito por Benjamin C. Pierce et al.

> **Nota:** Este é um projeto independente de estudo e tradução comunitária. O material original em inglês e os direitos autorais pertencem aos respectivos autores da série *Software Foundations*.

## Sobre o Livro

*Programming Language Foundations* explora a teoria formal de linguagens de programação usando o assistente de provas **Rocq** (anteriormente conhecido como Coq). Entre os temas abordados estão:

- Equivalência de programas e lógica de Hoare
- Semântica operacional de pequeno passo (*small-step*)
- Sistemas de tipos e segurança de tipos (*progress* e *preservation*)
- Subtipagem (*subtyping*), registros e referências mutáveis
- Cálculo lambda simplesmente tipado (STLC) e extensões

## Progresso da Tradução

- [ ] **Preface** — Prefácio
- [ ] **Equiv** — Equivalência de Programas
- [ ] **Hoare** — Lógica de Hoare (Parte 1)
- [ ] **Hoare2** — Lógica de Hoare (Parte 2)
- [ ] **HoareAsLogic** — Lógica de Hoare como uma Lógica
- [ ] **Smallstep** — Semântica Operacional de Pequeno Passo
- [ ] **Types** — Sistemas de Tipos
- [ ] **Stlc** — O Cálculo Lambda Simplesmente Tipado
- [ ] **StlcProp** — Propriedades do STLC
- [ ] **MoreStlc** — Mais sobre o Cálculo Lambda Simplesmente Tipado
- [ ] **Sub** — Subtipagem
- [ ] **Typechecking** — Um Verificador de Tipos para o STLC
- [ ] **Records** — Adicionando Registros ao STLC
- [ ] **References** — Tipando Referências Mutáveis
- [ ] **RecordSub** — Subtipagem com Registros
- [ ] **Norm** — Propriedades de Normalização do STLC
- [ ] **LibTactics** — Uma Breve Introdução à Biblioteca `LibTactics`
- [ ] **UseTactics** — Uso Prático de Táticas
- [ ] **UseAuto** — Teoria e Prática de Automação com `auto`
- [ ] **PE** — Avaliação Parcial
- [ ] **Postscript** — Posfácio

## Pré-requisitos e Configuração

Para compilar e verificar as provas deste repositório localmente, você precisará do **Rocq / Coq** instalado (recomendado via `opam`).

1. **Clone o repositório:**
   ```bash
   git clone [https://github.com/SEU-USUARIO/programming-language-foundations-pt-br.git](https://github.com/SEU-USUARIO/programming-language-foundations-pt-br.git)
   cd programming-language-foundations-pt-br