(* PREFÁCIO *)

(*************************************** Bem-vindo *********************************)

(* Este livro eletrônico é um panorama dos conceitos básicos do estudo matemático de 
programas e linguagens de programação. Os tópicos incluem o uso avançado do 
assistente de provas Rocq, semântica operacional, lógica de Hoare e sistemas de 
tipos estáticos. A exposição é voltada para um público amplo, de estudantes avançados 
de graduação a doutorandos e pesquisadores. Não se pressupõe conhecimento prévio 
específico em lógica ou linguagens de programação, embora algum grau de maturidade 
matemática seja útil.

Assim como todos os livros da série Software Foundations, este é cem por cento 
formalizado e verificado por máquina: o texto inteiro é, literalmente, um script 
para o Rocq. Ele foi feito para ser lido ao lado (ou dentro) de uma sessão 
interativa com o Rocq. Todos os detalhes do texto são totalmente formalizados no Rocq, 
e a maioria dos exercícios é pensada para ser resolvida usando o Rocq.

Os arquivos estão organizados em uma sequência de capítulos centrais — que cobrem 
cerca de meio semestre de conteúdo e formam uma narrativa linear coerente —, além de 
vários capítulos ''derivados'' (offshoot) que abordam tópicos adicionais. Todos os 
capítulos centrais são adequados tanto para estudantes de graduação avançados quanto 
para alunos de pós-graduação.

O livro se apoia no material de Logical Foundations (Software Foundations, volume 1). 
Ele pode ser usado em conjunto com esse volume para um curso de um semestre sobre 
teoria das linguagens de programação. Ou, para turmas em que os alunos já conhecem 
parte ou todo o conteúdo de Logical Foundations, há material adicional suficiente 
para preencher a maior parte de um semestre apenas com este livro. *)

(************************************ Visão geral **********************************)

(* O livro desenvolve dois fios conceituais principais:

(1) técnicas formais para raciocinar sobre as propriedades de programas específicos 
(por exemplo, o fato de que uma função de ordenação ou um compilador obedece a alguma 
especificação formal); e

(2) o uso de sistemas de tipos para estabelecer garantias de bom comportamento para 
todos os programas de uma dada linguagem de programação (por exemplo, o fato de que 
programas Java bem tipados não podem ser subvertidos em tempo de execução).

Cada um desses temas já é rico o bastante para preencher um curso inteiro por si só, 
e abordar os dois juntos significa naturalmente que muita coisa ficará por dizer. 
Ainda assim, esperamos que os leitores percebam que esses temas iluminam e amplificam 
um ao outro, e que reuni-los cria uma boa base para se aprofundar em qualquer um 
deles. Algumas sugestões de leitura complementar podem ser encontradas no capítulo de 
Posfácio. Informações bibliográficas de todas as obras citadas podem ser encontradas 
no arquivo Bib. *)

(*** Verificação de Programas ***)

(* Na primeira parte do livro, introduzimos dois tópicos amplos de importância 
crítica na construção de software (e hardware) confiável: técnicas para provar 
propriedades específicas de programas particulares e para provar propriedades gerais 
de linguagens de programação inteiras.

Para ambos os casos, a primeira coisa de que precisamos é de uma maneira de 
representar programas como objetos matemáticos, para que possamos falar sobre eles 
com precisão, além de maneiras de descrever seu comportamento em termos de funções ou 
relações matemáticas. Nossas principais ferramentas para essas tarefas são a sintaxe 
abstrata e a semântica operacional, um método de especificar linguagens de 
programação escrevendo interpretadores abstratos. No início, trabalhamos com 
semântica operacional no chamado estilo ''big-step'' (passos grandes), que leva a 
definições simples e legíveis quando aplicável. Mais adiante, mudamos para um estilo 
de mais baixo nível, o ''small-step'' (passos pequenos), que ajuda a fazer algumas 
distinções úteis (por exemplo, entre diferentes tipos de comportamentos de programas 
que não terminam) e que é aplicável a uma gama mais ampla de recursos de linguagem, 
incluindo concorrência.

A primeira linguagem de programação que consideramos em detalhes é a Imp, uma pequena 
linguagem didática (toy language) que captura os recursos centrais da programação 
imperativa convencional: variáveis, atribuição, condicionais e laços.

Estudamos duas maneiras diferentes de raciocinar sobre as propriedades dos programas 
Imp. Primeiro, consideramos o que significa dizer que dois programas Imp são 
equivalentes no sentido intuitivo de que exibem o mesmo comportamento quando iniciados 
em qualquer estado inicial de memória. Essa noção de equivalência torna-se, então, um 
critério para julgar a correção de metaprogramas — programas que manipulam outros 
programas, como compiladores e otimizadores. Construímos um otimizador simples para 
Imp e provamos que ele é correto.

Segundo, desenvolvemos uma metodologia para provar que um dado programa Imp satisfaz 
algumas especificações formais de seu comportamento. Introduzimos a noção de triplas 
de Hoare — programas Imp anotados com pré e pós-condições que descrevem o que esperam 
que seja verdadeiro sobre a memória na qual são iniciados e o que prometem tornar 
verdadeiro sobre a memória na qual terminam — e os princípios de raciocínio da Lógica 
de Hoare, uma lógica específica de domínio especializada para um raciocínio 
composicional conveniente sobre programas imperativos, com conceitos como 
''invariante de laço'' integrados.

Esta parte do curso destina-se a dar aos leitores uma amostra das ideias-chave e das 
ferramentas matemáticas usadas em uma ampla variedade de tarefas de verificação de 
software e hardware do mundo real. *)

(*** Sistemas de Tipos ***)

(* Nosso outro grande tópico, cobrindo aproximadamente a segunda metade do livro, são 
os sistemas de tipos — ferramentas poderosas para estabelecer propriedades de todos os 
programas em uma determinada linguagem.

Os sistemas de tipos são o exemplo mais consolidado e popular de uma classe altamente 
bem-sucedida de técnicas de verificação formal conhecida como métodos formais leves 
(lightweight formal methods). Trata-se de técnicas de raciocínio de poder modesto — 
modesto o suficiente para que verificadores automáticos possam ser incorporados a 
compiladores, ligadores (linkers) ou analisadores de programas e, assim, ser aplicados 
mesmo por programadores não familiarizados com as teorias subjacentes. Outros exemplos 
de métodos formais leves incluem verificadores de modelos (model checkers) de 
hardware e software, verificadores de contratos e técnicas de monitoramento em tempo 
de execução.

Isso também fecha um ciclo completo com o início do livro: a linguagem cujas 
propriedades estudamos nesta parte, o cálculo lambda simplesmente tipado, é 
essencialmente um modelo simplificado do próprio núcleo do Rocq!*)

(*** Leitura Complementar ***)

(* Este texto foi concebido para ser autocontido, mas os leitores que buscam um 
tratamento mais aprofundado de tópicos específicos encontrarão algumas sugestões de 
leitura complementar no capítulo de Posfácio. *)

(********************************* Aspectos Práticos ********************************)

(*** Formato de Citação Recomendado ***)

(* Se você quiser fazer referência a este volume em seus próprios textos, por favor 
faça-o da seguinte forma: 

    @book            {Pierce:SF2,
    author       =   {Benjamin C. Pierce and
                     Arthur Azevedo de Amorim and
                     Chris Casinghino and
                     Marco Gaboardi and
                     Michael Greenberg and
                     Cătălin Hriţcu and
                     Vilhelm Sjöberg and
                     Andrew Tolmach and
                     Brent Yorgey},
    editor       =   {Benjamin C. Pierce},
    title        =   "Programming Language Foundations",
    series       =   "Software Foundations",
    volume       =   "2",
    year         =   "2026",
    publisher    =   "Electronic textbook",
    note         =   {Version 7.1,
                      \URL{http://softwarefoundations.cis.upenn.edu} },
    }
    
*)

(********************************** Nota para Instrutores ***************************)

(* Se você planeja usar estes materiais em seu próprio curso, sem dúvida encontrará 
coisas que gostaria de alterar, melhorar ou adicionar. Suas contribuições são 
bem-vindas! Por favor, consulte o Prefácio de Logical Foundations para obter 
instruções.*)

(********************************** Agradecimentos *********************************)

(* O desenvolvimento da série Software Foundations foi apoiado, em parte, pela 
National Science Foundation por meio da bolsa NSF Expeditions 1521523, The Science 
of Deep Specification. *)